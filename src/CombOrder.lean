import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer coefficient rows, extended by zero. Relations compare terms without any division. -/
namespace PartialComb

abbrev Row := ℤ → ℤ

def NN (a : Row) : Prop := ∀ i, 0 ≤ a i

def Live (a : Row) : Prop := ∃ i, 0 < a i

def L (a : Row) : Row := fun i ↦ a (i - 1)

def mulRow (t : ℤ) (a : Row) : Row := fun i ↦ t * a i

def Before (a b : Row) : Prop := ∀ i j : ℤ, i < j → a j * b i ≤ a i * b j

infix:50 " ≼ₚ " => Before

def minor (a b : Row) (k : ℤ) : ℤ := a k * b (k + 1) - a (k + 1) * b k

def stepRow (t : ℤ) (f : Row) : Row := f + mulRow t (L f)

variable {a b c : Row}

theorem remainder (u w : Row) (k : ℤ) :
    let f := u + L w
    minor f (L (L f)) k - minor (L u) (L f) k =
      (w (k - 1 - 1) * f k - w k * f (k - 1 - 1)) + minor u (L (L f)) k :=
  by simp only [minor, L, Pi.add_apply, add_sub_cancel_right]; ring

theorem splitStep (f u : Row) (q t k : ℤ) :
    let p := stepRow t f
    minor p (L (mulRow q p + u)) k =
      q * minor f (L f) k + minor f (L u) k +
      t * (q * minor f (L (L f)) k - minor (L u) (L f) k) +
      q * t ^ 2 * minor f (L f) (k - 1) :=
  by simp only [minor, L, stepRow, mulRow, Pi.add_apply, add_sub_cancel_right,
      sub_add_cancel] ; ring

theorem NN.shift (ha : NN a) : NN (L a) := fun _ ↦ ha _

theorem NN.add (ha : NN a) (hb : NN b) : NN (a + b) :=
  fun i ↦ add_nonneg (ha i) (hb i)

theorem NN.scale (ha : NN a) {t : ℤ} (ht : 0 ≤ t) : NN (mulRow t a) :=
  fun i ↦ mul_nonneg ht (ha i)

theorem Live.shift (ha : Live a) : Live (L a) :=
  ha.elim fun i hi ↦ ⟨i + 1, by simpa only [L, add_sub_cancel_right] using hi⟩

theorem Before.refl (x : Row) : x ≼ₚ x :=
  fun _ _ _ ↦ le_of_eq (mul_comm _ _)

theorem Before.shift (h : a ≼ₚ b) : L a ≼ₚ L b :=
  fun i j hij ↦ h (i - 1) (j - 1) (sub_lt_sub_right hij _)

theorem Before.minor_nn (h : a ≼ₚ b) (k : ℤ) : 0 ≤ minor a b k :=
  sub_nonneg.mpr (h k (k + 1) (Int.lt_add_one_iff.mpr le_rfl))

theorem Before.add_right (h : a ≼ₚ b) (g : a ≼ₚ c) : a ≼ₚ b + c :=
  fun i j hij ↦ by simpa only [Pi.add_apply, mul_add] using add_le_add (h i j hij) (g i j hij)

theorem Before.add_left (h : a ≼ₚ c) (g : b ≼ₚ c) : a + b ≼ₚ c :=
  fun i j hij ↦ by simpa only [Pi.add_apply, add_mul] using add_le_add (h i j hij) (g i j hij)

theorem Before.scale_left (h : a ≼ₚ b) {t : ℤ} (ht : 0 ≤ t) : mulRow t a ≼ₚ b :=
  fun i j hij ↦ by simpa only [mulRow, mul_assoc] using mul_le_mul_of_nonneg_left (h i j hij) ht

theorem Before.scale_right (h : a ≼ₚ b) {t : ℤ} (ht : 0 ≤ t) : a ≼ₚ mulRow t b :=
  fun i j hij ↦ by simpa only [mulRow, mul_left_comm t] using
    mul_le_mul_of_nonneg_left (h i j hij) ht

/-- Transitivity remains valid when the middle row has zeros at either tested index. -/
theorem Before.trans (h : a ≼ₚ b) (g : b ≼ₚ c) (ha : NN a) (hc : NN c) (hb : Live b) :
    a ≼ₚ c :=
  fun i j hij ↦
    if h0 : a j * c i ≤ 0 then h0.trans (mul_nonneg (ha i) (hc j))
    else
      have pos := lt_of_not_ge h0
      have aj := pos_of_mul_pos_left pos (hc i)
      have ci := pos_of_mul_pos_right pos (ha j)
      have mid : 0 < b i ∨ 0 < b j :=
        hb.elim fun k hk ↦
          if hkj : k < j then
            Or.inr (pos_of_mul_pos_right ((mul_pos aj hk).trans_le (h k j hkj)) (ha k))
          else
            Or.inl (pos_of_mul_pos_left
              ((mul_pos hk ci).trans_le (g i k (hij.trans_le (le_of_not_gt hkj)))) (hc k))
      mid.elim
        (fun bi ↦ le_of_mul_le_mul_left
          (by linarith only [mul_le_mul_of_nonneg_right (h i j hij) (hc i),
                             mul_le_mul_of_nonneg_left (g i j hij) (ha i)]) bi)
        (fun bj ↦ le_of_mul_le_mul_left
          (by linarith only [mul_le_mul_of_nonneg_right (h i j hij) (hc j),
                             mul_le_mul_of_nonneg_left (g i j hij) (ha j)]) bj)

/-- Only a support implication is needed. No ratios are evaluated at a zero. -/
theorem before_of_adjacent (ha : NN a) (hb : NN b) (hl : a ≼ₚ L a)
    (supp : ∀ i, 0 < b i → 0 < a (i - 1)) (adj : ∀ i, 0 ≤ minor a b i) :
    a ≼ₚ b :=
  fun i j hij ↦
    Int.leInduction (m := i + 1) (motive := fun n _ ↦ a n * b i ≤ a i * b n)
      (sub_nonneg.mp (adj i))
      (fun n hin ih ↦
        if hz : a (n + 1) * b i ≤ 0 then hz.trans (mul_nonneg (ha i) (hb _))
        else
          have hp := lt_of_not_ge hz
          have ha₁ := pos_of_mul_pos_left hp (hb i)
          have hb₀ := supp i (pos_of_mul_pos_right hp (ha _))
          have hn : 0 < a n :=
            by simpa only [L, add_sub_cancel_right] using
              pos_of_mul_pos_right
                ((mul_pos ha₁ hb₀).trans_le (hl i (n + 1) (by omega))) (ha i)
          have hn₁ : a (n + 1) * b n ≤ a n * b (n + 1) := sub_nonneg.mp (adj n)
          le_of_mul_le_mul_left (by
            linarith only [mul_le_mul_of_nonneg_left ih (ha (n + 1)),
                           mul_le_mul_of_nonneg_left hn₁ (ha i)]) hn)
      j (Int.add_one_le_iff.mpr hij)

/-- The term linear in the new tooth weight is nonnegative, even at q = 1. -/
theorem tooth_term {u w : Row} {q : ℤ} (hq : 1 ≤ q)
    (hwf : w ≼ₚ u + L w) (hu2 : u ≼ₚ L (L (u + L w)))
    (hf2 : u + L w ≼ₚ L (L (u + L w))) (k : ℤ) :
    let f := u + L w
    0 ≤ q * minor f (L (L f)) k - minor (L u) (L f) k :=
  let f := u + L w
  have h₁ := hwf (k - 1 - 1) k (by omega)
  have h₂ := hu2.minor_nn k
  have h₃ := mul_le_mul_of_nonneg_right hq (hf2.minor_nn k)
  have decomp : minor f (L (L f)) k - minor (L u) (L f) k =
      (w (k - 1 - 1) * f k - w k * f (k - 1 - 1)) + minor u (L (L f)) k :=
    remainder u w k
  by dsimp only [f] at *; linarith only [decomp, h₁, h₂, h₃]

/-- The pair here is U, W, where W = qU + V and the chosen-joint row is LV. -/
structure Good (u w : Row) : Prop where
  nu : NN u
  nw : NN w
  up : 0 < u 0
  wp : 0 < w 0
  wu : w ≼ₚ u
  uw : u ≼ₚ L w

namespace Good

variable {u w : Row} (g : Good u w)
include g

theorem liveU : Live u := ⟨0, g.up⟩

theorem liveW : Live w := ⟨0, g.wp⟩

theorem lcU : u ≼ₚ L u := g.uw.trans g.wu.shift g.nu g.nu.shift g.liveW.shift

theorem uf : u ≼ₚ u + L w := (Before.refl u).add_right g.uw

theorem fl : u + L w ≼ₚ L u := g.lcU.add_left g.wu.shift

theorem nf : NN (u + L w) := g.nu.add g.nw.shift

theorem liveF : Live (u + L w) := ⟨0, add_pos_of_pos_of_nonneg g.up (g.nw.shift 0)⟩

theorem lcF : u + L w ≼ₚ L (u + L w) :=
  g.fl.trans g.uf.shift g.nf g.nf.shift g.liveU.shift

theorem step_adj {q t : ℤ} (hq : 1 ≤ q) (ht : 0 ≤ t) (k : ℤ) :
    let p := stepRow t (u + L w)
    0 ≤ minor p (L (mulRow q p + u)) k :=
  let f := u + L w
  have wf := g.wu.trans g.uf g.nw g.nf g.liveU
  have f2 := g.lcF.trans g.lcF.shift g.nf g.nf.shift.shift g.liveF.shift
  have u2 := g.uf.trans f2 g.nu g.nf.shift.shift g.liveF
  have q0 : 0 ≤ q := le_trans (by decide : (0 : ℤ) ≤ 1) hq
  le_trans (
    add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg q0 (g.lcF.minor_nn k)) (g.fl.minor_nn k))
        (mul_nonneg ht (tooth_term hq wf u2 f2 k)))
      (mul_nonneg (mul_nonneg q0 (sq_nonneg t)) (g.lcF.minor_nn (k - 1)))
  ) (le_of_eq (splitStep f u q t k).symm)

end Good

theorem Good.step {u w : Row} (g : Good u w) {q t : ℤ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    let p := stepRow t (u + L w)
    Good p (mulRow q p + u) :=
  let f := u + L w
  let p := stepRow t f
  have q0 : 0 ≤ q := le_trans (by decide : (0 : ℤ) ≤ 1) hq
  have np : NN p := g.nf.add (g.nf.shift.scale ht)
  have pu : ∀ k, u k ≤ p k :=
    fun k ↦ (le_add_of_nonneg_right (g.nw.shift k)).trans
      (le_add_of_nonneg_right (mul_nonneg ht (g.nf.shift k)))
  have pp : 0 < p 0 := g.up.trans_le (pu 0)
  have fp : f ≼ₚ p := (Before.refl f).add_right (g.lcF.scale_right ht)
  have plf : p ≼ₚ L f := g.lcF.add_left ((Before.refl _).scale_left ht)
  have lp := plf.trans fp.shift np np.shift g.liveF.shift
  have up := g.uf.trans fp g.nu np g.liveF
  have supp : ∀ i, 0 < L (mulRow q p + u) i → 0 < p (i - 1) :=
    fun i pos ↦ lt_of_not_ge fun hz ↦
      (not_le_of_gt pos) (add_nonpos (mul_nonpos_of_nonneg_of_nonpos q0 hz)
        ((pu (i - 1)).trans hz))
  ⟨np, (np.scale q0).add g.nu, pp, add_pos_of_nonneg_of_pos (mul_nonneg q0 pp.le) g.up,
    ((Before.refl p).scale_left q0).add_left up,
    before_of_adjacent np ((np.scale q0).add g.nu).shift lp supp (g.step_adj hq ht)⟩

end PartialComb
