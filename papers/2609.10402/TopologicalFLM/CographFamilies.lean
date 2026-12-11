module

public import TopologicalFLM.SetWeights
public import Mathlib.Data.Finset.NAry

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange
open Finset
variable {α : Type*} [DecidableEq α] {s t : Finset α}

/-- An atomic hereditary family on a specified ground set. -/
structure Tile (s : Finset α) where
  sets : Finset (Finset α)
  empty : ∅ ∈ sets
  atom : ∀ x ∈ s, {x} ∈ sets
  ground : ∀ a ∈ sets, a ⊆ s
  sub : ∀ a ∈ sets, ∀ b ⊆ a, b ∈ sets

def Tile.add (X : Tile s) (Y : Tile t) : Tile (s ∪ t) where
  sets := X.sets ∪ Y.sets
  empty := mem_union_left _ X.empty
  atom x hx := Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (X.atom x) (Y.atom x))
  ground a ha := (Finset.mem_union.mp ha).elim (fun h => (X.ground a h).trans Finset.subset_union_left)
    (fun h => (Y.ground a h).trans Finset.subset_union_right)
  sub a ha b hb := Finset.mem_union.mpr ((Finset.mem_union.mp ha).imp (fun h => X.sub a h b hb) (fun h => Y.sub a h b hb))

def unions (X Y : Finset (Finset α)) := Finset.image₂ (· ∪ ·) X Y
theorem join_mem {a b : Finset α} {X Y : Finset (Finset α)} (h : a ∈ X) (h' : b ∈ Y) :
    a ∪ b ∈ unions X Y := Finset.mem_image₂.mpr ⟨_,h,_,h',rfl⟩

def Tile.mul (X : Tile s) (Y : Tile t) : Tile (s ∪ t) where
  sets := unions X.sets Y.sets
  empty := by simpa using join_mem X.empty Y.empty
  atom x hx := by
    rcases Finset.mem_union.mp hx with h|h
    · simpa using join_mem (X.atom x h) Y.empty
    simpa using join_mem X.empty (Y.atom x h)
  ground a ha := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp ha
    exact Finset.union_subset_union (X.ground _ hu) (Y.ground _ hv)
  sub a ha b hb := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp ha
    have eq : b ∩ u ∪ (b ∩ v) = b := by
      ext i
      simp only [Finset.mem_union,Finset.mem_inter]
      have h : i ∈ b → i ∈ u ∨ i ∈ v := fun h => Finset.mem_union.mp (hb h)
      tauto
    rw [← eq]
    exact join_mem (X.sub _ hu _ Finset.inter_subset_right) (Y.sub _ hv _ Finset.inter_subset_right)

structure Grid (s : Finset α) where
  C : Tile s
  I : Tile s
  extn : ∀ a ∈ C.sets, ∀ b ∈ I.sets, a.Nonempty → b.Nonempty → Disjoint a b →
    (∃ i ∈ b, insert i a ∈ C.sets) ∨ (∃ i ∈ a, insert i b ∈ I.sets)

namespace Grid
def flip (X : Grid s) : Grid s := ⟨X.I,X.C,fun a ha b hb h₁ h₂ hd => (X.extn b hb a ha h₂ h₁ hd.symm).symm⟩
theorem extend (X : Grid s) {a b : Finset α} (ha : a ∈ X.C.sets) (hb : b ∈ X.I.sets)
    (h : a.Nonempty) (hd : Disjoint a b) :
    (∃ i ∈ b, insert i a ∈ X.C.sets) ∨ (∃ i ∈ a, insert i b ∈ X.I.sets) := by
  rcases Finset.eq_empty_or_nonempty b with rfl|hn
  · obtain ⟨x,hx⟩ := h
    exact Or.inr ⟨x,hx,X.I.atom _ (X.C.ground _ ha hx)⟩
  exact X.extn a ha b hb h hn hd

/-- Disjoint union of cographs, expressed on clique and independent-set families. -/
def add (X : Grid s) (Y : Grid t) : Grid (s ∪ t) where
  C := X.C.add Y.C
  I := X.I.mul Y.I
  extn a ha b hb hn _ hd := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp hb
    rcases Finset.mem_union.mp ha with h|h
    · rcases X.extend h hu hn (hd.mono_right Finset.subset_union_left) with ⟨i,hi,e⟩|⟨i,hi,e⟩
      · exact Or.inl ⟨i,Finset.mem_union_left _ hi,Finset.mem_union_left _ e⟩
      refine Or.inr ⟨i,hi,?_⟩
      rw [← Finset.insert_union]; exact join_mem e hv
    rcases Y.extend h hv hn (hd.mono_right Finset.subset_union_right) with ⟨i,hi,e⟩|⟨i,hi,e⟩
    · exact Or.inl ⟨i,Finset.mem_union_right _ hi,Finset.mem_union_right _ e⟩
    refine Or.inr ⟨i,hi,?_⟩
    rw [← Finset.union_insert]; exact join_mem hu e

def mul (X : Grid s) (Y : Grid t) : Grid (s ∪ t) := (X.flip.add Y.flip).flip

def tile (X : Grid s) := X.C.mul X.I
theorem decomp (X : Grid s) {a : Finset α} (ha : a ∈ X.tile.sets) (hn : a.Nonempty) :
    ∃ u ∈ X.C.sets, ∃ v ∈ X.I.sets, u.Nonempty ∧ v.Nonempty ∧ u ∪ v = a := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_image₂.mp ha
  rcases Finset.eq_empty_or_nonempty u with rfl|h
  · obtain ⟨i,hi⟩ := hn
    simp only [Finset.empty_union] at hi
    exact ⟨{i},X.C.atom i (X.I.ground _ hv hi),v,hv,Finset.singleton_nonempty _,⟨i,hi⟩,by simp [hi]⟩
  rcases Finset.eq_empty_or_nonempty v with rfl|h'
  · obtain ⟨i,hi⟩ := h
    exact ⟨u,hu,{i},X.I.atom i (X.C.ground _ hu hi),⟨i,hi⟩,Finset.singleton_nonempty _,by simp [hi]⟩
  exact ⟨u,hu,v,hv,h,h',rfl⟩

theorem weak (X : Grid s) {a b : Finset α} (ha : a ∈ X.tile.sets) (hb : b ∈ X.tile.sets)
    (h : a.Nonempty) (hh : b.Nonempty) (hd : Disjoint a b) :
    (∃ i ∈ b, insert i a ∈ X.tile.sets) ∨ (∃ i ∈ a, insert i b ∈ X.tile.sets) := by
  obtain ⟨u,hu,v,hv,hn,_,rfl⟩ := X.decomp ha h
  obtain ⟨U,hU,V,hV,_,hN,rfl⟩ := X.decomp hb hh
  rcases X.extn u hu V hV hn hN (hd.mono Finset.subset_union_left Finset.subset_union_right) with
    ⟨i,hi,e⟩|⟨i,hi,e⟩
  · refine Or.inl ⟨i,Finset.mem_union_right _ hi,?_⟩
    rw [← Finset.insert_union]; exact join_mem e hv
  refine Or.inr ⟨i,Finset.mem_union_left _ hi,?_⟩
  rw [← Finset.union_insert]; exact join_mem hU e

def family [Fintype α] (X : Grid (Finset.univ : Finset α)) : Family α where
  sets := X.tile.sets.erase ∅
  ne _ ha := Finset.nonempty_iff_ne_empty.mpr (mem_erase.mp ha).1
  atom x := mem_erase.mpr ⟨by simp,X.tile.atom x (by simp)⟩
  sub _ ha b hb hn := mem_erase.mpr ⟨hn.ne_empty,X.tile.sub _ (mem_erase.mp ha).2 b hb⟩
  exchange _ ha _ hb hd := by
    obtain ⟨ha,ha'⟩ := mem_erase.mp ha
    obtain ⟨hb,hb'⟩ := mem_erase.mp hb
    rcases X.weak ha' hb' (Finset.nonempty_iff_ne_empty.mpr ha) (Finset.nonempty_iff_ne_empty.mpr hb) hd with
      ⟨i,hi,e⟩|⟨i,hi,e⟩
    · exact Or.inl ⟨i,hi,mem_erase.mpr ⟨by simp,e⟩⟩
    exact Or.inr ⟨i,hi,mem_erase.mpr ⟨by simp,e⟩⟩
end Grid
end Exchange

end TopologicalFLM
