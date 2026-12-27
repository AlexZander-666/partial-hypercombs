import CombFamilies

/-! Original vertex subsets. Every edge is tested by the cardinality of its intersection. -/
namespace PartialComb

open Finset

structure Net (α : Type) where
  pts : Finset α
  edges : Finset (Finset α)
  bounded : ∀ e ∈ edges, e ⊆ pts

namespace Net

variable {α : Type} [DecidableEq α]

def faces (g : Net α) : Family α :=
  g.pts.powerset.filter fun s ↦ ∀ e ∈ g.edges, (s ∩ e).card ≤ 1

def join (g : Net α) (v : α) (d : Finset α) : Net α where
  pts := g.pts ∪ insert v d
  edges := insert (insert v d) g.edges
  bounded := fun e he ↦ (mem_insert.mp he).elim
    (fun eq ↦ eq.symm ▸ subset_union_right)
    (fun hold ↦ (g.bounded e hold).trans subset_union_left)

variable {g : Net α} {d s : Finset α} {v x : α}

theorem mem_faces : s ∈ g.faces ↔ s ⊆ g.pts ∧ ∀ e ∈ g.edges, (s ∩ e).card ≤ 1 :=
  by simp only [faces, mem_filter, mem_powerset]

theorem join_iff (hv : v ∈ g.pts) :
    s ∈ (g.join v d).faces ↔
      s ⊆ g.pts ∪ d ∧ (s ∩ insert v d).card ≤ 1 ∧
      ∀ e ∈ g.edges, (s ∩ e).card ≤ 1 :=
  have pts : g.pts ∪ insert v d = g.pts ∪ d :=
    Finset.ext fun y ↦ by simp only [mem_union, mem_insert]; grind
  by simp only [mem_faces, join, pts, forall_mem_insert]

theorem fresh_faces (hd : Disjoint d g.pts) : fresh g.faces d :=
  fun _ hx _ hs hz ↦ disjoint_left.mp hd hx ((mem_faces.mp hs).1 hz)

theorem erase_new (hv : v ∈ g.pts) (hd : Disjoint d g.pts)
    (h : s ∈ (g.join v d).faces) (hx : x ∈ d) (hxs : x ∈ s) :
    s.erase x ∈ miss g.faces v :=
  have hs := (join_iff hv).mp h
  have uniq : ∀ y ∈ s, y ∈ insert v d → y = x :=
    fun _ hy he ↦ card_le_one_iff.mp hs.2.1 (mem_inter.mpr ⟨hy, he⟩)
      (mem_inter.mpr ⟨hxs, mem_insert_of_mem hx⟩)
  have sub : s.erase x ⊆ g.pts :=
    fun y hy ↦
      have hm := mem_erase.mp hy
      (mem_union.mp (hs.1 hm.2)).resolve_right fun hyd ↦
        hm.1 (uniq y hm.2 (mem_insert_of_mem hyd))
  have ok : ∀ e ∈ g.edges, (s.erase x ∩ e).card ≤ 1 :=
    fun e he ↦ (card_le_card (inter_subset_inter (erase_subset x s) (Subset.refl e))).trans
      (hs.2.2 e he)
  have nv : v ∉ s.erase x :=
    fun hm ↦ disjoint_left.mp hd hx ((uniq v (mem_erase.mp hm).2 (mem_insert_self _ _)) ▸ hv)
  mem_miss.mpr ⟨mem_faces.mpr ⟨sub, ok⟩, nv⟩


theorem old_stays (hv : v ∈ g.pts) (hd : Disjoint d g.pts)
    (hs : s ∈ g.faces) : s ∈ (g.join v d).faces :=
  have h := mem_faces.mp hs
  have only : ∀ y ∈ s ∩ insert v d, y = v :=
    fun _ hy ↦
      have hm := mem_inter.mp hy
      (mem_insert.mp hm.2).resolve_right fun hyd ↦ disjoint_left.mp hd hyd (h.1 hm.1)
  (join_iff hv).mpr ⟨h.1.trans subset_union_left,
    card_le_one.mpr fun y hy z hz ↦ (only y hy).trans (only z hz).symm, h.2⟩

theorem insert_new (hv : v ∈ g.pts) (hd : Disjoint d g.pts)
    (hx : x ∈ d) (hs : s ∈ miss g.faces v) : insert x s ∈ (g.join v d).faces :=
  have hm := mem_miss.mp hs
  have h := mem_faces.mp hm.1
  have sub : insert x s ⊆ g.pts ∪ d :=
    insert_subset (mem_union_right _ hx) (h.1.trans subset_union_left)
  have only : ∀ y ∈ insert x s ∩ insert v d, y = x :=
    fun _ hy ↦
      have hy' := mem_inter.mp hy
      (mem_insert.mp hy'.1).resolve_right fun hys ↦
        (mem_insert.mp hy'.2).elim (fun ev ↦ hm.2 (ev ▸ hys))
          (fun hyd ↦ disjoint_left.mp hd hyd (h.1 hys))
  have ok : ∀ e ∈ g.edges, (insert x s ∩ e).card ≤ 1 :=
    fun e he ↦
      have small : insert x s ∩ e ⊆ s ∩ e :=
        fun y hy ↦
          have hy' := mem_inter.mp hy
          have hn : y ≠ x := fun eq ↦ disjoint_left.mp hd hx (eq ▸ g.bounded e he hy'.2)
          mem_inter.mpr ⟨(mem_insert.mp hy'.1).resolve_left hn, hy'.2⟩
      (card_le_card small).trans (h.2 e he)
  (join_iff hv).mpr ⟨sub, card_le_one.mpr fun y hy z hz ↦
    (only y hy).trans (only z hz).symm, ok⟩


theorem faces_join (hv : v ∈ g.pts) (hd : Disjoint d g.pts) :
    (g.join v d).faces = extend g.faces v d :=
  Finset.ext fun s ↦
    ⟨fun hs ↦
      if hitNew : ∃ x ∈ d, x ∈ s then
        hitNew.elim fun x hx ↦
          mem_union_right _ (mem_pick.mpr ⟨x, hx.1, s.erase x,
            erase_new hv hd hs hx.1 hx.2, insert_erase hx.2⟩)
      else
        have h := (join_iff hv).mp hs
        have sub : s ⊆ g.pts := fun y hy ↦
          (mem_union.mp (h.1 hy)).resolve_right fun hyd ↦ hitNew ⟨y, hyd, hy⟩
        mem_union_left _ (mem_faces.mpr ⟨sub, h.2.2⟩),
     fun hs ↦ (mem_union.mp hs).elim (old_stays hv hd) fun hp ↦
       (mem_pick.mp hp).elim fun _x hx ↦ hx.2.elim fun _z hz ↦
         hz.2 ▸ insert_new hv hd hx.1 hz.1⟩

end Net

end PartialComb
