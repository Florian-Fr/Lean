import RandomThresholds.PlanarEnumerationGraftBoundary
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- Relabeling a genuine rooted polygon relabels its entire ordered boundary. -/
def OrderedDisk.relabel {m : ℕ} (K : OrderedDisk V m) (p : Equiv.Perm V) : OrderedDisk V m where
  disk := K.disk.map p
  isBall := K.isBall.map p p.injective
  order := p ∘ K.order
  injective := p.injective.comp K.injective
  boundary := by
    intro f
    rw [← map_pseudomanifoldBoundary K.disk 2 p.injective,mem_map_iff]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨hne,i,hsub⟩ := (K.boundary s).mp hs
      refine ⟨hne.image _,i,?_⟩
      simpa [Function.comp_def] using Finset.image_subset_image hsub (f:=p)
    · rintro ⟨hne,i,hsub⟩
      let s := f.image p.symm
      have he : s.image p=f := by
        simp [s,Finset.image_image]
      refine ⟨s,?_,he⟩
      apply (K.boundary s).mpr
      refine ⟨hne.image _,i,?_⟩
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      have hh := hsub hv
      simp only [Function.comp_apply,mem_insert,mem_singleton] at hh ⊢
      rcases hh with rfl | rfl <;> simp

omit [Finite V] in theorem OrderedDisk.relabel_rel {m : ℕ} (K : OrderedDisk V m) (p : Equiv.Perm V) :
    OrderedDisk.Rel K (K.relabel p) :=
  ⟨p,rfl,fun _ => rfl⟩

#print axioms OrderedDisk.relabel
end RandomThresholds.PlanarEnumeration
