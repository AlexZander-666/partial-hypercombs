import CombAudit

/-! Contracts for the original count, its entire support, and the two prefix rows. -/
namespace PartialComb
open Finset Vertex

def literal (n ℓ : ℕ) (S : Finset ℕ) (j : ℕ) : ℕ :=
  let joints := (range (n + 1)).image joint
  let teeth := (range (n + 1)).filter (· ∈ S)
  let privateSpine := fun i ↦ (range (ℓ - 2)).image (inner (i + 1))
  let privateTooth := fun i ↦ (range (ℓ - 1)).image (tip i)
  let ground := joints ∪ (range n).biUnion privateSpine ∪ teeth.biUnion privateTooth
  let spine := (range n).image fun i ↦
    insert (joint i) (insert (joint (i + 1)) (privateSpine i))
  let pendants := teeth.image fun i ↦ insert (joint i) (privateTooth i)
  (ground.powerset.filter fun U ↦
    U.card = j ∧ ∀ e ∈ spine ∪ pendants, (U ∩ e).card ≤ 1).card

def Original : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → 3 ≤ ℓ → ∀ S : Finset ℕ, S ⊆ range (n + 1) →
  ∀ j : ℕ, 1 ≤ j → (∃ k : ℕ, j < k ∧ 0 < literal n ℓ S k) →
    literal n ℓ S j ^ 2 ≥ literal n ℓ S (j - 1) * literal n ℓ S (j + 1)

def Support : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → 3 ≤ ℓ → ∀ S : Finset ℕ, S ⊆ range (n + 1) →
  ∀ j : ℕ, 0 < literal n ℓ S j ↔ j ≤ n + S.card

def Signs : Prop :=
  ∀ (n ℓ : ℕ) (S : Finset ℕ), 3 ≤ ℓ → ∀ j : ℤ,
  let a := A (prefixNet ℓ S n) n
  let b := B (prefixNet ℓ S n) n
  0 ≤ a j ^ 2 - a (j - 1) * a (j + 1) ∧
  0 ≤ b j ^ 2 - b (j - 1) * b (j + 1) ∧
  0 ≤ 2 * a j * b j - a (j - 1) * b (j + 1) - b (j - 1) * a (j + 1)

example : Original := task26
example : Support := count_support
example : Signs := all_signs

#print literal
#print Original
#print Support
#print Signs
#print axioms literal
#print axioms Original
#print axioms Support
#print axioms Signs
end PartialComb
