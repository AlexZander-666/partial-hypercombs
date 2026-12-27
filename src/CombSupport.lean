import CombSolution

/-! Exact endpoints of the two rows and of the original count. -/
namespace PartialComb

open Finset

structure Band (a : Row) (m : ℤ) : Prop where
  top : 0 ≤ m
  nn : NN a
  pos : ∀ k, 0 < a k ↔ 0 ≤ k ∧ k ≤ m

def height (n : ℕ) (S : Finset ℕ) : ℤ :=
  (n : ℤ) + (((range (n + 1)).filter (· ∈ S)).card : ℤ)

def flag (i : ℕ) (S : Finset ℕ) : ℤ := if i ∈ S then 1 else 0

theorem height_zero (S : Finset ℕ) : height 0 S = flag 0 S :=
  by by_cases h : 0 ∈ S <;> simp [height, flag, filter_singleton, h]

theorem height_step (n : ℕ) (S : Finset ℕ) :
    height (n + 1) S = height n S + 1 + flag (n + 1) S :=
  have hnot : n + 1 ∉ (range (n + 1)).filter (· ∈ S) := by simp
  by
    simp only [height, flag, range_add_one (n := n + 1), filter_insert]
    split <;> first | (rw [card_insert_of_notMem hnot]; omega) | omega

theorem band_unit : Band unitRow 0 :=
  ⟨le_rfl, unit_nn, fun k ↦ by unfold unitRow; split <;> omega⟩

theorem sum_pos {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x + y ↔ 0 < x ∨ 0 < y := by omega

variable {a b : Row} {m t : ℤ}

theorem Band.grow (ha : Band a m) (ht : 0 < t) :
    Band (stepRow t a) (m + 1) :=
  ⟨by have := ha.top; omega, ha.nn.add (ha.nn.shift.scale ht.le),
   fun k ↦
    have h₁ := sum_pos (ha.nn k) (mul_nonneg ht.le (ha.nn (k - 1)))
    have h₂ := ha.top
    by simp only [stepRow, Pi.add_apply, mulRow, L, h₁, mul_pos_iff_of_pos_left ht, ha.pos]
       omega⟩

theorem Band.tooth {ℓ : ℕ} (ha : Band a m) (hℓ : 3 ≤ ℓ) (S : Finset ℕ) (i : ℕ) :
    Band (stepRow (tw ℓ S i) a) (m + flag i S) :=
  if hi : i ∈ S then
    by simpa only [tw, flag, hi, if_true] using (ha.grow
      (show (0 : ℤ) < ((ℓ - 1 : ℕ) : ℤ) by omega))
  else
    have hz : stepRow (tw ℓ S i) a = a :=
      funext fun k ↦ by simp [tw, hi, stepRow, mulRow]
    by rw [hz, flag, if_neg hi, add_zero]; exact ha

theorem Band.add_inside (ha : Band a m) (hb : NN b)
    (sub : ∀ k, 0 < b k → 0 ≤ k ∧ k ≤ m) : Band (a + b) m :=
  ⟨ha.top, ha.nn.add hb, fun k ↦
    (sum_pos (ha.nn k) (hb k)).trans
      ⟨fun h ↦ h.elim (ha.pos k).mp (sub k), fun h ↦ Or.inl ((ha.pos k).mpr h)⟩⟩

theorem Band.spine (ha : Band a m) (ht : 0 < t) (hb : NN b)
    (sub : ∀ k, 0 < b k → 0 ≤ k ∧ k ≤ m + 1) :
    Band (spineRow t a b) (m + 1) :=
  have e : spineRow t a b = stepRow t a + b :=
    funext fun k ↦ by simp only [spineRow, stepRow, Pi.add_apply]; ring
  (congrArg (fun f ↦ Band f (m + 1)) e).mpr ((ha.grow ht).add_inside hb sub)

structure Supports (n ℓ : ℕ) (S : Finset ℕ) : Prop where
  band : Band (A (prefixNet ℓ S n) n) (height n S)
  nn : NN (B (prefixNet ℓ S n) n)
  sub : ∀ k, 0 < B (prefixNet ℓ S n) n k → 0 ≤ k ∧ k ≤ height n S + 1

theorem supports (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) : Supports n ℓ S :=
  Nat.rec (motive := fun i ↦ Supports i ℓ S)
    (have init : Band (A (prefixNet ℓ S 0) 0) (height 0 S) :=
       by rw [(base_rows ℓ S).1, height_zero]
          simpa only [zero_add] using (band_unit.tooth hℓ S 0)
     ⟨init, by rw [(base_rows ℓ S).2]; exact unit_nn.shift,
      fun k hk ↦
        have hk₀ : 0 ≤ height Nat.zero S := init.top
        have hk₁ : 0 < unitRow (k - 1) := by simpa only [(base_rows ℓ S).2, L] using hk
        have hk₂ := (band_unit.pos _).mp hk₁
        by omega⟩)
    (fun i ih ↦
      have hn := next_rows i ℓ S
      have hq : (0 : ℤ) < ((ℓ - 2 : ℕ) : ℤ) := by omega
      have hs := ih.band.spine hq ih.nn ih.sub
      ⟨by rw [hn.1, height_step]; exact hs.tooth hℓ S (i + 1),
       by rw [hn.2]; exact ih.band.nn.shift,
       fun k hk ↦
         have hk₁ : 0 < A (prefixNet ℓ S i) i (k - 1) := by simpa only [hn.2, L] using hk
         have hk₂ := (ih.band.pos _).mp hk₁
         have hp : 0 ≤ flag (i + 1) S := by unfold flag; split <;> decide
         by rw [height_step]; omega⟩) n

theorem B_support (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) (k : ℤ) :
    0 < B (prefixNet ℓ S (n + 1)) (n + 1) k ↔ 1 ≤ k ∧ k ≤ height n S + 1 :=
  by rw [(next_rows n ℓ S).2, L, (supports n ℓ S hℓ).band.pos]; omega

theorem faces_support (n ℓ : ℕ) (S : Finset ℕ) (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n) :
    Band (counts (prefixNet ℓ S n).faces) (height n S) :=
  have hs := supports n ℓ S hℓ
  have bound : ∀ k, 0 < B (prefixNet ℓ S n) n k → 0 ≤ k ∧ k ≤ height n S :=
    fun k hk ↦
      have pred : n = n - 1 + 1 := by omega
      have pos : 0 ≤ flag (n - 1 + 1) S := by unfold flag; split <;> decide
      have hk₁ : 0 < B (prefixNet ℓ S (n - 1 + 1)) (n - 1 + 1) k :=
        by rw [← pred]; exact hk
      have hk₂ := (B_support (n - 1) ℓ S hℓ k).mp hk₁
      by rw [pred, height_step]; omega
  (congrArg (fun x ↦ Band x (height n S))
    (decompose (prefixNet ℓ S n).faces (Vertex.joint n))).mpr (hs.band.add_inside hs.nn bound)

theorem height_eq {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (n + 1)) :
    height n S = ((n + S.card : ℕ) : ℤ) :=
  have eq : (range (n + 1)).filter (· ∈ S) = S :=
    Finset.ext fun _ ↦ ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨hS h, h⟩⟩
  by rw [height, eq, Int.natCast_add]

theorem count_support (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 3 ≤ ℓ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1)) (j : ℕ) :
    0 < count n ℓ S j ↔ j ≤ n + S.card :=
  have h := (faces_support n ℓ S hℓ hn).pos j
  by rw [resume_count, height_eq hS] at h; omega

theorem interior_iff (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 3 ≤ ℓ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1)) (j : ℕ) :
    (∃ t : ℕ, j < t ∧ 0 < count n ℓ S t) ↔ j < n + S.card :=
  ⟨fun h ↦ h.elim fun t ht ↦ ht.1.trans_le ((count_support n ℓ hn hℓ S hS t).mp ht.2),
   fun h ↦ ⟨n + S.card, h, (count_support n ℓ hn hℓ S hS _).mpr le_rfl⟩⟩

end PartialComb
