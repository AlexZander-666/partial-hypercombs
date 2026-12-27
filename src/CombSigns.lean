import CombOrder

/-! The two component differences and their mixed term, on the very same prefix. -/
namespace PartialComb

def delta (a : Row) (j : ℤ) : ℤ := a j ^ 2 - a (j - 1) * a (j + 1)

def mixed (a b : Row) (j : ℤ) : ℤ :=
  2 * a j * b j - a (j - 1) * b (j + 1) - b (j - 1) * a (j + 1)

structure Separate (a b : Row) : Prop where
  aa : a ≼ₚ L a
  bb : b ≼ₚ L b
  ab : a ≼ₚ L b
  ba : b ≼ₚ L a

theorem delta_minor (a : Row) (j : ℤ) : delta a j = minor a (L a) j :=
  by simp only [minor, delta, L, add_sub_cancel_right]; ring

theorem mixed_minor (a b : Row) (j : ℤ) :
    mixed a b j = minor a (L b) j + minor b (L a) j :=
  by simp only [minor, mixed, L, add_sub_cancel_right]; ring

theorem delta_sum (a b : Row) (j : ℤ) :
    delta (a + b) j = delta a j + delta b j + mixed a b j :=
  by simp only [delta, mixed, Pi.add_apply]; ring

theorem Separate.signs {a b : Row} (s : Separate a b) (j : ℤ) :
    0 ≤ delta a j ∧ 0 ≤ delta b j ∧ 0 ≤ mixed a b j :=
  ⟨(s.aa.minor_nn j).trans_eq (delta_minor a j).symm,
   (s.bb.minor_nn j).trans_eq (delta_minor b j).symm,
   (add_nonneg (s.ab.minor_nn j) (s.ba.minor_nn j)).trans_eq (mixed_minor a b j).symm⟩

theorem Separate.total {a b : Row} (s : Separate a b) (j : ℤ) :
    0 ≤ delta (a + b) j :=
  have z := s.signs j
  (add_nonneg (add_nonneg z.1 z.2.1) z.2.2).trans_eq (delta_sum a b j).symm

theorem Good.separateStep {u w : Row} (g : Good u w) {t : ℤ} (ht : 0 ≤ t) :
    Separate (stepRow t (u + L w)) (L u) :=
  let f := u + L w
  let p := stepRow t f
  have np : NN p := g.nf.add (g.nf.shift.scale ht)
  have fp : f ≼ₚ p := (Before.refl f).add_right (g.lcF.scale_right ht)
  have plf : p ≼ₚ L f := g.lcF.add_left ((Before.refl _).scale_left ht)
  ⟨plf.trans fp.shift np np.shift g.liveF.shift, g.lcU.shift,
   plf.trans g.fl.shift np g.nu.shift.shift g.liveF.shift,
   (g.uf.trans fp g.nu np g.liveF).shift⟩

def unitRow : Row := fun i ↦ if i = 0 then 1 else 0

theorem unit_nn : NN unitRow := fun _ ↦ by simp [unitRow]; split <;> decide

theorem unit_lc : unitRow ≼ₚ L unitRow :=
  fun i j hij ↦
    have h : unitRow j * L unitRow i = 0 :=
      if hj : j = 0 then by simp [hj, L, unitRow, show i - 1 ≠ 0 by omega]
      else by simp [unitRow, hj]
    (le_of_eq h).trans (mul_nonneg (unit_nn i) (unit_nn.shift j))

/-- A certificate for both the last-joint rows and the next step. -/
structure Valid (q : ℤ) (a b : Row) : Prop where
  signs : Separate a b
  comparison : ∃ v, b = L v ∧ Good a (mulRow q a + v)

theorem initial {q t : ℤ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    Valid q (stepRow t unitRow) (L unitRow) :=
  let a := stepRow t unitRow
  have q0 : 0 ≤ q := le_trans (by decide : (0 : ℤ) ≤ 1) hq
  have na : NN a := unit_nn.add (unit_nn.shift.scale ht)
  have u0 : 0 < unitRow 0 := by decide
  have la : 0 < a 0 := add_pos_of_pos_of_nonneg u0 (unit_nn.shift.scale ht 0)
  have live : Live unitRow := ⟨0, u0⟩
  have ua : unitRow ≼ₚ a := (Before.refl _).add_right (unit_lc.scale_right ht)
  have al : a ≼ₚ L unitRow := unit_lc.add_left ((Before.refl _).scale_left ht)
  have lc := al.trans ua.shift na na.shift live.shift
  ⟨⟨lc, unit_lc.shift, al.trans unit_lc.shift na unit_nn.shift.shift live.shift, ua.shift⟩,
   unitRow, rfl, na, (na.scale q0).add unit_nn, la,
   add_pos_of_nonneg_of_pos (mul_nonneg q0 la.le) u0,
   ((Before.refl _).scale_left q0).add_left ua, (lc.scale_right q0).add_right al⟩

def spineRow (q : ℤ) (a b : Row) : Row := (a + b) + mulRow q (L a)

theorem spine_decomp (q : ℤ) (a b v : Row) (hv : b = L v) :
    spineRow q a b = a + L (mulRow q a + v) :=
  funext fun k ↦ by simp only [spineRow, mulRow, Pi.add_apply, L, hv]; ring

theorem Valid.next {q t : ℤ} {a b : Row} (s : Valid q a b) (hq : 1 ≤ q) (ht : 0 ≤ t) :
    Valid q (stepRow t (spineRow q a b)) (L a) :=
  s.comparison.elim fun v hv ↦
    (congrArg (fun f ↦ Valid q (stepRow t f) (L a)) (spine_decomp q a b v hv.1)).mpr
      ⟨hv.2.separateStep ht, a, rfl, hv.2.step hq ht⟩

end PartialComb
