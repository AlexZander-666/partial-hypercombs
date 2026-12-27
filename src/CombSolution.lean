import CombModel

/-! Both updates, from the literal graph to the certified coefficient rows. -/
namespace PartialComb

open Finset Vertex

def A (g : Net Vertex) (i : ℕ) : Row := counts (miss g.faces (joint i))
def B (g : Net Vertex) (i : ℕ) : Row := counts (hit g.faces (joint i))

def tw (ℓ : ℕ) (S : Finset ℕ) (i : ℕ) : ℤ :=
  if i ∈ S then ((ℓ - 1 : ℕ) : ℤ) else 0

theorem tw_nn (ℓ : ℕ) (S : Finset ℕ) (i : ℕ) : 0 ≤ tw ℓ S i :=
  by unfold tw; split <;> omega

theorem seed_faces : seed.faces = {∅, {joint 0}} :=
  Finset.ext fun s ↦ by simp [Net.mem_faces, seed, subset_singleton_iff]

theorem seed_A : A seed 0 = unitRow :=
  funext fun k ↦ by
    simp [A, seed_faces, miss, counts, slice, unitRow, filter_insert, filter_singleton,
      eq_comm (a := k)]
    split <;> simp

theorem seed_B : B seed 0 = L unitRow :=
  funext fun k ↦ by
    simp [B, seed_faces, hit, counts, slice, L, unitRow, filter_insert, filter_singleton,
      sub_eq_zero, eq_comm (a := k)]
    split <;> simp

theorem tooth_rows {g : Net Vertex} {ℓ i : ℕ} (S : Finset ℕ)
    (hv : joint i ∈ g.pts) (hd : Disjoint (leaves ℓ i) g.pts) :
    A (adorn ℓ S i g) i = stepRow (tw ℓ S i) (A g i) ∧
    B (adorn ℓ S i g) i = B g i :=
  if hi : i ∈ S then
    have h := old_counts (Net.fresh_faces hd) (show joint i ∉ leaves ℓ i by simp [leaves])
    by simpa only [A, B, adorn, hi, if_true, tw, Net.faces_join hv hd, card_leaves] using h
  else by simp [adorn, tw, hi, stepRow, mulRow, funext_iff]

theorem spine_rows (n ℓ : ℕ) (S : Finset ℕ) :
    let g := prefixNet ℓ S n
    let h := appendSpine ℓ n g
    A h (n + 1) = spineRow ((ℓ - 2 : ℕ) : ℤ) (A g n) (B g n) ∧
    B h (n + 1) = L (A g n) :=
  have hv : joint n ∈ (prefixNet ℓ S n).pts :=
    (prefix_pts n ℓ S).symm ▸ joint_mem n ℓ S
  have hd := fresh_core n ℓ S
  have h := new_counts (Net.fresh_faces hd) (by simp [core]) (joint n)
  by simpa only [A, B, appendSpine, Net.faces_join hv hd, card_core] using h

theorem base_rows (ℓ : ℕ) (S : Finset ℕ) :
    A (prefixNet ℓ S 0) 0 = stepRow (tw ℓ S 0) unitRow ∧
    B (prefixNet ℓ S 0) 0 = L unitRow :=
  by simpa only [prefixNet, seed_A, seed_B] using
    (tooth_rows (g := seed) (ℓ := ℓ) (i := 0) S (by simp [seed])
      (by simp [seed, leaves, disjoint_left]))

theorem next_rows (n ℓ : ℕ) (S : Finset ℕ) :
    let g := prefixNet ℓ S n
    let h := prefixNet ℓ S (n + 1)
    A h (n + 1) = stepRow (tw ℓ S (n + 1))
      (spineRow ((ℓ - 2 : ℕ) : ℤ) (A g n) (B g n)) ∧
    B h (n + 1) = L (A g n) :=
  have ht := tooth_rows S (last_joint _ _ _) (fresh_tooth n ℓ S)
  have hs := spine_rows n ℓ S
  ⟨ht.1.trans (congrArg (stepRow _) hs.1), ht.2.trans hs.2⟩

theorem valid_rows (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) :
    Valid ((ℓ - 2 : ℕ) : ℤ) (A (prefixNet ℓ S n) n) (B (prefixNet ℓ S n) n) :=
  have hq : (1 : ℤ) ≤ ((ℓ - 2 : ℕ) : ℤ) := by omega
  Nat.rec (motive := fun i ↦
      Valid ((ℓ - 2 : ℕ) : ℤ) (A (prefixNet ℓ S i) i) (B (prefixNet ℓ S i) i))
    ((congrArg₂ (Valid _) (base_rows ℓ S).1 (base_rows ℓ S).2).mpr
      (initial hq (tw_nn ℓ S 0)))
    (fun k ih ↦ (congrArg₂ (Valid _) (next_rows k ℓ S).1 (next_rows k ℓ S).2).mpr
      (ih.next hq (tw_nn ℓ S (k + 1)))) n

theorem all_signs (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) (j : ℤ) :
    let a := A (prefixNet ℓ S n) n
    let b := B (prefixNet ℓ S n) n
    0 ≤ delta a j ∧ 0 ≤ delta b j ∧ 0 ≤ mixed a b j :=
  (valid_rows n ℓ S hℓ).signs.signs j

theorem delta_faces (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) (j : ℤ) :
    0 ≤ delta (counts (prefixNet ℓ S n).faces) j :=
  (congrArg (fun a ↦ 0 ≤ delta a j)
    (decompose (prefixNet ℓ S n).faces (joint n))).mpr
      ((valid_rows n ℓ S hℓ).signs.total j)

/-- No upper cutoff is needed. Indices beyond the support also satisfy weak log-concavity. -/
theorem log_concave (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) (j : ℕ) (hj : 1 ≤ j) :
    count n ℓ S (j - 1) * count n ℓ S (j + 1) ≤ count n ℓ S j ^ 2 :=
  have h := sub_nonneg.mp (delta_faces n ℓ S hℓ j)
  have pred : (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) := by omega
  have succ : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by omega
  by rw [pred, succ, resume_count, resume_count, resume_count] at h; exact_mod_cast h

/-- Original quantifiers. Existence of an occupied degree above j says j is below the top. -/
theorem task26 (n ℓ : ℕ) (_hn : 1 ≤ n) (hℓ : 3 ≤ ℓ) (S : Finset ℕ)
    (_hS : S ⊆ range (n + 1)) (j : ℕ) (hj : 1 ≤ j)
    (_interior : ∃ t : ℕ, j < t ∧ 0 < count n ℓ S t) :
    count n ℓ S j ^ 2 ≥ count n ℓ S (j - 1) * count n ℓ S (j + 1) :=
  log_concave n ℓ S hℓ j hj

end PartialComb
