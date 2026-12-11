module

public import FewVertices.InscribedRealization

@[expose] public section

/-! # Relabeling and restricting an inscribed realization -/

noncomputable section
namespace FewVertices

open TopComb

/-- Pull back an inscribed realization along a face-preserving relabeling. -/
def InscribedRealization.comap {N M r : ℕ} {K : Cx N} {L : Cx M}
    (P : InscribedRealization L r) (g : Fin (N+1) → Fin (M+1))
    (hi : Set.InjOn g {v | {v} ∈ K.faces}) (hs : ∀ s ∈ K.faces, s.image g ∈ L.faces) :
    InscribedRealization K r where
  vertices := P.vertices
  position := P.position ∘ g
  sphere_mem := P.sphere_mem
  full := P.full
  labels := fun v hv => P.labels (by simpa using hs {v} hv)
  injective := fun x hx y hy eq => hi hx hy (P.injective (by simpa using hs {x} hx)
    (by simpa using hs {y} hy) eq)
  independent := by
    intro s h
    classical
    let e : s ↪ s.image g :=
      ⟨fun v => ⟨g v.val, Finset.mem_image_of_mem g v.property⟩,
        fun x y eq => Subtype.ext <| hi
          (K.down_closed s h _ (Finset.singleton_subset_iff.mpr x.property) (Finset.singleton_nonempty _))
          (K.down_closed s h _ (Finset.singleton_subset_iff.mpr y.property) (Finset.singleton_nonempty _))
          (congrArg Subtype.val eq)⟩
    exact (P.independent (s.image g) (hs s h)).comp_embedding e
  supports := by
    intro s h
    obtain ⟨f,hon,hoff,hlt⟩ := P.supports (s.image g) (hs s h)
    refine ⟨f,fun v hv => hon _ (Finset.mem_image_of_mem g hv), ?_, hlt⟩
    simpa only [Finset.coe_image, Set.image_image, Function.comp_def] using hoff

/-- A complex whose active labels inject into `Fin r` can be placed in one
facet of an inscribed r-simplex, given its boundary realization. -/
def InscribedRealization.of_simplexBoundary {N r : ℕ} {K : Cx N}
    (P : InscribedRealization (sigmaF ({Finset.univ} : Set (Finset (Fin (r+1))))) r)
    (e : {v : Fin (N+1) // {v} ∈ K.faces} ↪ Fin r) : InscribedRealization K r := by
  classical
  let g (v : Fin (N+1)) : Fin (r+1) := if hv : {v} ∈ K.faces then (e ⟨v,hv⟩).castSucc else Fin.last r
  refine P.comap g ?_ ?_
  · intro x hx y hy eq
    change {x} ∈ K.faces at hx
    change {y} ∈ K.faces at hy
    have hxy : (e ⟨x,hx⟩).castSucc = (e ⟨y,hy⟩).castSucc := by simpa [g,hx,hy] using eq
    exact congrArg Subtype.val (e.injective (Fin.castSucc_injective _ hxy))
  · intro s hs
    have hne := K.nonempty_of_mem s hs
    refine ⟨hne.image _, ?_⟩
    rintro t (rfl : t = Finset.univ) ht
    have hm := ht (Finset.mem_univ (Fin.last r))
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hm
    have ha := K.down_closed s hs _ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    simp [g,ha] at heq

end FewVertices
