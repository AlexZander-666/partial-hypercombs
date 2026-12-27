import CombGraph

/-! Explicit labelled vertices, all edges, powerset count, and the prefix construction. -/
namespace PartialComb

open Finset

inductive Vertex where
  | joint (i : ℕ)
  | inner (i a : ℕ)
  | tip (i a : ℕ)
  deriving DecidableEq

open Vertex

/-- Private vertices on spine edge i, with one-based edge numbers. -/
def core (ℓ i : ℕ) : Finset Vertex := (range (ℓ - 2)).image (inner i)

/-- Private vertices on a tooth at joint i, with zero-based joint numbers. -/
def leaves (ℓ i : ℕ) : Finset Vertex := (range (ℓ - 1)).image (tip i)

def spineEdge (ℓ k : ℕ) : Finset Vertex :=
  insert (joint k) (insert (joint (k + 1)) (core ℓ (k + 1)))

def toothEdge (ℓ i : ℕ) : Finset Vertex := insert (joint i) (leaves ℓ i)

def vertices (n ℓ : ℕ) (S : Finset ℕ) : Finset Vertex :=
  (range (n + 1)).image joint ∪
  (range n).biUnion (fun k ↦ core ℓ (k + 1)) ∪
  ((range (n + 1)).filter (· ∈ S)).biUnion (leaves ℓ)

def edges (n ℓ : ℕ) (S : Finset ℕ) : Finset (Finset Vertex) :=
  (range n).image (spineEdge ℓ) ∪
  ((range (n + 1)).filter (· ∈ S)).image (toothEdge ℓ)

/-- This count uses no generation rule for independent sets. -/
def count (n ℓ : ℕ) (S : Finset ℕ) (j : ℕ) : ℕ :=
  ((vertices n ℓ S).powerset.filter fun z ↦
    z.card = j ∧ ∀ e ∈ edges n ℓ S, (z ∩ e).card ≤ 1).card

def seed : Net Vertex where
  pts := {joint 0}
  edges := ∅
  bounded := fun _ he ↦ False.elim (notMem_empty _ he)

def adorn (ℓ : ℕ) (S : Finset ℕ) (i : ℕ) (g : Net Vertex) : Net Vertex :=
  if i ∈ S then g.join (joint i) (leaves ℓ i) else g

def appendSpine (ℓ n : ℕ) (g : Net Vertex) : Net Vertex :=
  g.join (joint n) (insert (joint (n + 1)) (core ℓ (n + 1)))

def prefixNet (ℓ : ℕ) (S : Finset ℕ) : ℕ → Net Vertex
  | 0 => adorn ℓ S 0 seed
  | n + 1 => adorn ℓ S (n + 1) (appendSpine ℓ n (prefixNet ℓ S n))

variable {n ℓ : ℕ} {S : Finset ℕ}

theorem card_core (ℓ i : ℕ) : (core ℓ i).card = ℓ - 2 :=
  (card_image_of_injective _ (show Function.Injective (inner i) from
    fun _ _ h ↦ (Vertex.inner.inj h).2)).trans (card_range _)

theorem card_leaves (ℓ i : ℕ) : (leaves ℓ i).card = ℓ - 1 :=
  (card_image_of_injective _ (show Function.Injective (tip i) from
    fun _ _ h ↦ (Vertex.tip.inj h).2)).trans (card_range _)

theorem joint_mem (n ℓ : ℕ) (S : Finset ℕ) : joint n ∈ vertices n ℓ S :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨n, mem_range_succ_iff.mpr le_rfl, rfl⟩))

theorem vertices_succ (n ℓ : ℕ) (S : Finset ℕ) :
    vertices (n + 1) ℓ S = vertices n ℓ S ∪
      insert (joint (n + 1)) (core ℓ (n + 1)) ∪
      (if n + 1 ∈ S then leaves ℓ (n + 1) else ∅) :=
  Finset.ext fun x ↦ by
    simp only [vertices, range_add_one, image_insert, filter_insert, biUnion_insert,
      mem_union, mem_insert]
    split <;> simp only [biUnion_insert, mem_union, notMem_empty] <;> grind

theorem edges_succ (n ℓ : ℕ) (S : Finset ℕ) :
    edges (n + 1) ℓ S = insert (spineEdge ℓ n) (edges n ℓ S) ∪
      (if n + 1 ∈ S then {toothEdge ℓ (n + 1)} else ∅) :=
  Finset.ext fun x ↦ by
    simp only [edges, range_add_one, image_insert, filter_insert, mem_union, mem_insert]
    split <;> simp only [image_insert, mem_singleton, mem_insert, notMem_empty] <;> grind

theorem join_pts {g : Net Vertex} {v : Vertex} (hv : v ∈ g.pts) (d : Finset Vertex) :
    (g.join v d).pts = g.pts ∪ d :=
  Finset.ext fun x ↦ by simp only [Net.join, mem_union, mem_insert]; grind

theorem adorn_pts {g : Net Vertex} {i : ℕ} (hv : joint i ∈ g.pts) (ℓ : ℕ) (S : Finset ℕ) :
    (adorn ℓ S i g).pts = g.pts ∪ (if i ∈ S then leaves ℓ i else ∅) :=
  by unfold adorn; split <;> simp only [join_pts hv, union_empty]

theorem adorn_edges (g : Net Vertex) (i ℓ : ℕ) (S : Finset ℕ) :
    (adorn ℓ S i g).edges = g.edges ∪ (if i ∈ S then {toothEdge ℓ i} else ∅) :=
  by unfold adorn; split <;> simp [Net.join, toothEdge]

theorem last_joint (g : Net Vertex) (n ℓ : ℕ) :
    joint (n + 1) ∈ (appendSpine ℓ n g).pts :=
  mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))

theorem prefix_pts (n ℓ : ℕ) (S : Finset ℕ) :
    (prefixNet ℓ S n).pts = vertices n ℓ S :=
  Nat.rec (motive := fun k ↦ (prefixNet ℓ S k).pts = vertices k ℓ S)
    (by rw [prefixNet, adorn_pts (show joint 0 ∈ seed.pts by simp [seed])]
        by_cases h : 0 ∈ S <;> simp [vertices, seed, filter_singleton, h])
    (fun k ih ↦
      have hv : joint k ∈ (prefixNet ℓ S k).pts := ih.symm ▸ joint_mem k ℓ S
      by rw [prefixNet, adorn_pts (last_joint _ _ _), vertices_succ, appendSpine,
        join_pts hv, ih]) n

theorem prefix_edges (n ℓ : ℕ) (S : Finset ℕ) :
    (prefixNet ℓ S n).edges = edges n ℓ S :=
  Nat.rec (motive := fun k ↦ (prefixNet ℓ S k).edges = edges k ℓ S)
    (by rw [prefixNet, adorn_edges]
        by_cases h : 0 ∈ S <;> simp [edges, seed, filter_singleton, h])
    (fun k ih ↦ by
      simp only [prefixNet, adorn_edges, edges_succ, appendSpine, Net.join, spineEdge, ih]) n

theorem fresh_core (n ℓ : ℕ) (S : Finset ℕ) :
    Disjoint (insert (joint (n + 1)) (core ℓ (n + 1))) (prefixNet ℓ S n).pts :=
  by simp [prefix_pts, vertices, disjoint_left, core, leaves]; grind

theorem fresh_tooth (n ℓ : ℕ) (S : Finset ℕ) :
    Disjoint (leaves ℓ (n + 1)) (appendSpine ℓ n (prefixNet ℓ S n)).pts :=
  by simp [appendSpine, Net.join, prefix_pts, vertices, disjoint_left, core, leaves]; grind

theorem resume_count (n ℓ : ℕ) (S : Finset ℕ) (j : ℕ) :
    counts (prefixNet ℓ S n).faces j = (count n ℓ S j : ℤ) :=
  by simp only [counts, slice, Net.faces, prefix_pts, prefix_edges, count, filter_filter,
    Int.natCast_inj, and_comm]

end PartialComb
