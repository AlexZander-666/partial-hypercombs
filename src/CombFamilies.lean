import CombSigns
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-! Counting actual finite subsets. A new edge may contribute just one fresh label. -/
namespace PartialComb

open Finset

variable {α : Type} [DecidableEq α]

abbrev Family (α : Type) := Finset (Finset α)

def slice (f : Family α) (k : ℤ) : Family α := f.filter fun s ↦ (s.card : ℤ) = k

def counts (f : Family α) : Row := fun k ↦ ((slice f k).card : ℤ)

def miss (f : Family α) (v : α) : Family α := f.filter fun s ↦ v ∉ s

def hit (f : Family α) (v : α) : Family α := f.filter fun s ↦ v ∈ s

def fresh (f : Family α) (d : Finset α) : Prop := ∀ x ∈ d, ∀ s ∈ f, x ∉ s

def pick (f : Family α) (d : Finset α) : Family α :=
  (d ×ˢ f).image fun z ↦ insert z.1 z.2

def extend (f : Family α) (v : α) (d : Finset α) : Family α :=
  f ∪ pick (miss f v) d

variable {f g : Family α} {d : Finset α} {v x : α} {s : Finset α}

@[simp] theorem mem_pick : s ∈ pick f d ↔ ∃ x ∈ d, ∃ z ∈ f, insert x z = s :=
  by simp [pick, and_assoc]

@[simp] theorem mem_miss : s ∈ miss f v ↔ s ∈ f ∧ v ∉ s := mem_filter

@[simp] theorem mem_hit : s ∈ hit f v ↔ s ∈ f ∧ v ∈ s := mem_filter

theorem fresh.forMiss {v : α} (h : fresh f d) : fresh (miss f v) d :=
  fun x hx s hs ↦ h x hx s (mem_miss.mp hs).1

omit [DecidableEq α] in
theorem fresh.sub {e : Finset α} (h : fresh f d) (he : e ⊆ d) : fresh f e :=
  fun x hx ↦ h x (he hx)

theorem decompose (f : Family α) (v : α) :
    counts f = counts (miss f v) + counts (hit f v) :=
  funext fun k ↦
    have h := card_filter_add_card_filter_not (s := slice f k) (fun s ↦ v ∈ s)
    by simpa only [counts, slice, miss, hit, filter_filter, Pi.add_apply,
      and_comm, ← Int.natCast_add, add_comm] using congrArg (fun n : ℕ ↦ (n : ℤ)) h.symm

omit [DecidableEq α] in
theorem fresh.forSlice {k : ℤ} (h : fresh f d) : fresh (slice f k) d :=
  fun x hx z hz ↦ h x hx z (mem_filter.mp hz).1

theorem fresh.pick_inj (h : fresh f d) :
    Set.InjOn (fun z : α × Finset α ↦ insert z.1 z.2) ↑(d ×ˢ f) :=
  fun z hz w hw he ↦
    have az := mem_product.mp hz
    have aw := mem_product.mp hw
    have heq : insert z.1 z.2 = insert w.1 w.2 := he
    have st : z.1 ∈ insert w.1 w.2 := heq ▸ mem_insert_self _ _
    have same : z.1 = w.1 := (mem_insert.mp st).resolve_right (h _ az.1 _ aw.2)
    have right : z.2 = w.2 :=
      calc
        z.2 = (insert z.1 z.2).erase z.1 := (erase_insert (h _ az.1 _ az.2)).symm
        _ = (insert w.1 w.2).erase w.1 := congrArg₂ Finset.erase heq same
        _ = w.2 := erase_insert (h _ aw.1 _ aw.2)
    Prod.ext same right

theorem fresh.pick_card (h : fresh f d) : (pick f d).card = d.card * f.card :=
  (card_image_of_injOn h.pick_inj).trans (card_product d f)

theorem fresh.insert_size {k : ℤ} (h : fresh f d) (hx : x ∈ d) (hs : s ∈ f) :
    ((insert x s).card : ℤ) = k ↔ (s.card : ℤ) = k - 1 :=
  by rw [card_insert_of_notMem (h x hx s hs)]; omega

theorem fresh.pick_slice (h : fresh f d) (k : ℤ) :
    slice (pick f d) k = pick (slice f (k - 1)) d :=
  Finset.ext fun _z ↦
    ⟨fun hz ↦
      have hz' := mem_filter.mp hz
      (mem_pick.mp hz'.1).elim fun x hx ↦ hx.2.elim fun s hs ↦
        have hk : ((insert x s).card : ℤ) = k :=
          (congrArg (fun t : Finset α ↦ (t.card : ℤ)) hs.2).trans hz'.2
        mem_pick.mpr ⟨x, hx.1, s,
          mem_filter.mpr ⟨hs.1, (h.insert_size hx.1 hs.1).mp hk⟩, hs.2⟩,
     fun hz ↦
      (mem_pick.mp hz).elim fun x hx ↦ hx.2.elim fun s hs ↦
        have hs' := mem_filter.mp hs.1
        have hk : ((insert x s).card : ℤ) = k :=
          (h.insert_size hx.1 hs'.1).mpr hs'.2
        mem_filter.mpr ⟨mem_pick.mpr ⟨x, hx.1, s, hs'.1, hs.2⟩,
          (congrArg (fun t : Finset α ↦ (t.card : ℤ)) hs.2).symm.trans hk⟩⟩

theorem fresh.pick_counts (h : fresh f d) :
    counts (pick f d) = mulRow d.card (L (counts f)) :=
  funext fun k ↦ by
    simp only [counts, L, mulRow, h.pick_slice k, h.forSlice.pick_card, Int.natCast_mul]

theorem fresh.disjoint (h : fresh f d) (g : Family α) : Disjoint f (pick g d) :=
  disjoint_left.mpr fun s hs ht ↦
    (mem_pick.mp ht).elim fun x hx ↦ hx.2.elim fun z hz ↦
      h x hx.1 s hs (hz.2 ▸ mem_insert_self x z)

theorem counts_union (h : Disjoint f g) : counts (f ∪ g) = counts f + counts g :=
  funext fun k ↦
    have dh : Disjoint (slice f k) (slice g k) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) h
    have feq : slice (f ∪ g) k = slice f k ∪ slice g k := filter_union _ _ _
    by simp only [counts, feq, Pi.add_apply, card_union_of_disjoint dh, Int.natCast_add]

theorem new_miss (h : fresh f (insert x d)) (hx : x ∉ d) (v : α) :
    miss (extend f v (insert x d)) x = extend f v d :=
  Finset.ext fun s ↦
    ⟨fun hs ↦
      have h₀ := mem_miss.mp hs
      have hs' : s ∈ f ∪ pick (miss f v) (insert x d) := h₀.1
      mem_union.mpr ((mem_union.mp hs').imp_right fun hi ↦
        (mem_pick.mp hi).elim fun y hy ↦ hy.2.elim fun z hz ↦
          have hyx : y ≠ x := fun ey ↦
            h₀.2 ((show insert y z = s from hz.2) ▸ mem_insert.mpr (Or.inl ey.symm))
          mem_pick.mpr ⟨y, (mem_insert.mp hy.1).resolve_left hyx, z, hz⟩),
     fun hs ↦ (mem_union.mp hs).elim
       (fun hf ↦ mem_miss.mpr ⟨mem_union_left _ hf, h _ (mem_insert_self _ _) _ hf⟩)
       (fun hi ↦ (mem_pick.mp hi).elim fun y hy ↦ hy.2.elim fun z hz ↦
         have hn : x ∉ insert y z :=
           fun hm ↦ (mem_insert.mp hm).elim (fun ex ↦ hx (ex.symm ▸ hy.1))
             (h _ (mem_insert_self _ _) _ (mem_miss.mp hz.1).1)
         mem_miss.mpr ⟨mem_union_right _ (mem_pick.mpr
           ⟨y, mem_insert_of_mem hy.1, z, hz⟩), hz.2 ▸ hn⟩)⟩

theorem new_hit (h : fresh f (insert x d)) (v : α) :
    hit (extend f v (insert x d)) x = pick (miss f v) {x} :=
  Finset.ext fun s ↦
    ⟨fun hs ↦
      have h₀ := mem_hit.mp hs
      have ni : s ∉ f := fun hm ↦ h x (mem_insert_self _ _) s hm h₀.2
      have hi : s ∈ pick (miss f v) (insert x d) := (mem_union.mp h₀.1).resolve_left ni
      (mem_pick.mp hi).elim fun y hy ↦ hy.2.elim fun z hz ↦
        have hm : x ∈ insert y z := hz.2.symm ▸ h₀.2
        have same := (mem_insert.mp hm).resolve_right
          (h x (mem_insert_self _ _) z (mem_miss.mp hz.1).1)
        mem_pick.mpr ⟨y, mem_singleton.mpr same.symm, z, hz⟩,
     fun hs ↦ (mem_pick.mp hs).elim fun y hy ↦ hy.2.elim fun z hz ↦
       have same := mem_singleton.mp hy.1
       mem_hit.mpr ⟨mem_union_right _ (mem_pick.mpr
         ⟨y, mem_insert.mpr (Or.inl same), z, hz⟩),
         hz.2 ▸ mem_insert.mpr (Or.inl same.symm)⟩⟩

theorem pick_misses_old (hv : v ∉ d) (hs : s ∈ pick (miss f v) d) : v ∉ s :=
  (mem_pick.mp hs).elim fun y hy ↦ hy.2.elim fun z hz ↦
    have hn : v ∉ insert y z :=
      fun hm ↦ (mem_insert.mp hm).elim (fun e ↦ hv (e.symm ▸ hy.1)) (mem_miss.mp hz.1).2
    hz.2 ▸ hn

theorem old_miss (f : Family α) (hv : v ∉ d) :
    miss (extend f v d) v = miss f v ∪ pick (miss f v) d :=
  Finset.ext fun _ ↦
    ⟨fun hs ↦
      have h := mem_miss.mp hs
      mem_union.mpr ((mem_union.mp h.1).imp_left fun hf ↦ mem_miss.mpr ⟨hf, h.2⟩),
     fun hs ↦ (mem_union.mp hs).elim
       (fun hm ↦ mem_miss.mpr
         ⟨mem_union_left _ (mem_miss.mp hm).1, (mem_miss.mp hm).2⟩)
       (fun hi ↦ mem_miss.mpr ⟨mem_union_right _ hi, pick_misses_old hv hi⟩)⟩

theorem old_hit (f : Family α) (hv : v ∉ d) : hit (extend f v d) v = hit f v :=
  Finset.ext fun _ ↦
    ⟨fun hs ↦
      have h := mem_hit.mp hs
      mem_hit.mpr ⟨(mem_union.mp h.1).resolve_right (fun hi ↦ pick_misses_old hv hi h.2), h.2⟩,
     fun hs ↦ mem_hit.mpr ⟨mem_union_left _ (mem_hit.mp hs).1, (mem_hit.mp hs).2⟩⟩

theorem extend_counts (h : fresh f d) (v : α) :
    counts (extend f v d) =
      spineRow d.card (counts (miss f v)) (counts (hit f v)) :=
  (counts_union (h.disjoint (miss f v))).trans
    (congrArg₂ (· + ·) (decompose f v) h.forMiss.pick_counts)

theorem new_counts (h : fresh f (insert x d)) (hx : x ∉ d) (v : α) :
    counts (miss (extend f v (insert x d)) x) =
      spineRow d.card (counts (miss f v)) (counts (hit f v)) ∧
    counts (hit (extend f v (insert x d)) x) = L (counts (miss f v)) :=
  have hd := h.sub (subset_insert x d)
  have hs : fresh (miss f v) {x} :=
    h.forMiss.sub (singleton_subset_iff.mpr (mem_insert_self _ _))
  ⟨(congrArg counts (new_miss h hx v)).trans (extend_counts hd v),
   (congrArg counts (new_hit h v)).trans
     (hs.pick_counts.trans (funext fun i ↦ by simp [mulRow]))⟩

theorem old_counts (h : fresh f d) (hv : v ∉ d) :
    counts (miss (extend f v d) v) = stepRow d.card (counts (miss f v)) ∧
    counts (hit (extend f v d) v) = counts (hit f v) :=
  have hm : fresh (miss f v) d := h.forMiss
  ⟨(congrArg counts (old_miss f hv)).trans
    ((counts_union (hm.disjoint _)).trans (congrArg (counts (miss f v) + ·) hm.pick_counts)),
   congrArg counts (old_hit f hv)⟩

end PartialComb
