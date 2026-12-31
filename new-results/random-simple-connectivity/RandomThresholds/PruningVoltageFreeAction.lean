import RandomThresholds.PruningVoltageFlags

/-! The simplicial deck action is free and its orbit quotient has
exactly the original barycentric cell flags. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.TriComplex
open Finset

variable {V E F G : Type*} [Group G]
variable (X : TriComplex V E F) (φ : E → G)
variable (hφ : ∀ f : F, wordValue φ (X.faceWord f) = 1)

abbrev DeckOrbit := MulAction.orbitRel.Quotient G (LiftCell (G := G) (V := V) (E := E) (F := F))

def deckOrbitProject : DeckOrbit (G := G) (V := V) (E := E) (F := F) → Cell V E F :=
  Quotient.lift cellProject (by
    intro c d h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [← hg,cellProject_smul])

theorem cellProject_surj : Function.Surjective
    (cellProject : LiftCell (G := G) (V := V) (E := E) (F := F) → Cell V E F) := by
  intro c
  cases c with
  | vertex v => exact ⟨.vertex (1,v),rfl⟩
  | edge e => exact ⟨.edge (1,e),rfl⟩
  | face f => exact ⟨.face (1,f),rfl⟩

theorem deckOrbitProject_inj : Function.Injective (deckOrbitProject (G := G) (V := V) (E := E) (F := F)) := by
  intro c d h
  induction c using Quotient.inductionOn with
  | _ c =>
    induction d using Quotient.inductionOn with
    | _ d =>
      obtain ⟨g,hg,_⟩ := cellDeck_regular (G := G) (show cellProject d = cellProject c from h.symm)
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,hg⟩))

theorem deckOrbitProject_surj : Function.Surjective (deckOrbitProject (G := G) (V := V) (E := E) (F := F)) := by
  intro c
  obtain ⟨d,hd⟩ := cellProject_surj (G := G) c
  exact ⟨Quotient.mk _ d,hd⟩

noncomputable def deckOrbitEquiv : DeckOrbit (G := G) (V := V) (E := E) (F := F) ≃ Cell V E F :=
  Equiv.ofBijective _ ⟨deckOrbitProject_inj,deckOrbitProject_surj⟩

variable [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq G]

theorem deck_eq_one_of_smul_mem (g : G)
    {s : Finset (LiftCell (G := G) (V := V) (E := E) (F := F))}
    (hs : s ∈ (X.voltageCover φ hφ).barycentric)
    (u : LiftCell (G := G) (V := V) (E := E) (F := F))
    (hu : u ∈ s) (hg : g • u ∈ s) : g = 1 := by
  have hpair := (X.voltageCover φ hφ).simplex_pair hs hg hu
  have he := X.flagPair_project_eq φ hφ hpair (cellProject_smul g u)
  obtain ⟨k,hk,hu⟩ := cellDeck_regular (G := G) (show cellProject u = cellProject u from rfl)
  exact (hu g he).trans (hu 1 (one_smul _ _)).symm

theorem deck_translated_of_equal_project
    {s t : Finset (LiftCell (G := G) (V := V) (E := E) (F := F))}
    (hs : s ∈ (X.voltageCover φ hφ).barycentric)
    (ht : t ∈ (X.voltageCover φ hφ).barycentric)
    (he : s.image cellProject = t.image cellProject) :
    ∃ g : G, t = s.map ⟨(g • ·),MulAction.injective g⟩ := by
  obtain ⟨u,hu⟩ := hs.1
  have hm : cellProject u ∈ t.image cellProject := he ▸ mem_image_of_mem cellProject hu
  obtain ⟨v,hv,huv⟩ := mem_image.mp hm
  obtain ⟨g,hg,_⟩ := cellDeck_regular (G := G) huv.symm
  let s' := s.map ⟨(g • ·),MulAction.injective g⟩
  have hsf : s' ∈ (X.voltageCover φ hφ).barycentric :=
    AbstractSimplicialComplex.IsSimplicialAction.smul_mem (K := (X.voltageCover φ hφ).barycentric) g hs
  have hvs : v ∈ s' := Finset.mem_map.mpr ⟨u,hu,hg⟩
  have hpr : s'.image cellProject = t.image cellProject := by
    rw [← he]
    ext x
    simp only [s',mem_image,mem_map,Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨z,⟨y,hy,rfl⟩,h⟩
      exact ⟨y,hy,(cellProject_smul g y).symm.trans h⟩
    · rintro ⟨z,hz,h⟩
      exact ⟨g • z,⟨z,hz,rfl⟩,(cellProject_smul g z).trans h⟩
  refine ⟨g,?_⟩
  change t = s'
  ext z
  constructor
  · intro hz
    have hmem : cellProject z ∈ s'.image cellProject := hpr.symm ▸ mem_image_of_mem cellProject hz
    obtain ⟨y,hy,hyz⟩ := mem_image.mp hmem
    have h := X.lifted_flag_partner_unique φ hφ
      ((X.voltageCover φ hφ).simplex_pair hsf hvs hy)
      ((X.voltageCover φ hφ).simplex_pair ht hv hz) hyz
    rwa [h] at hy
  · intro hz
    have hmem : cellProject z ∈ t.image cellProject := hpr ▸ mem_image_of_mem cellProject hz
    obtain ⟨y,hy,hyz⟩ := mem_image.mp hmem
    have h := X.lifted_flag_partner_unique φ hφ
      ((X.voltageCover φ hφ).simplex_pair ht hv hy)
      ((X.voltageCover φ hφ).simplex_pair hsf hvs hz) hyz
    rwa [h] at hy

instance deck_isFreeSimplicialAction :
    (X.voltageCover φ hφ).barycentric.IsFreeSimplicialAction G where
  eq_one_of_smul_mem := X.deck_eq_one_of_smul_mem φ hφ
  exists_smul_eq_of_image_mk_eq := by
    intro s t hs ht he
    apply X.deck_translated_of_equal_project φ hφ hs ht
    ext z
    have h := congrArg (fun u : Set (DeckOrbit (G := G) (V := V) (E := E) (F := F)) =>
      (deckOrbitProject : DeckOrbit (G := G) → Cell V E F) '' u) he
    rw [Set.image_image,Set.image_image] at h
    change (cellProject '' (↑s : Set (LiftCell (G := G) (V := V) (E := E) (F := F))) : Set (Cell V E F)) =
      cellProject '' (↑t : Set (LiftCell (G := G) (V := V) (E := E) (F := F))) at h
    simpa only [Finset.mem_image,Set.mem_image,Finset.mem_coe] using
      Iff.of_eq (congrArg (fun w : Set (Cell V E F) => z ∈ w) h)

#print axioms deckOrbitEquiv
#print axioms deck_isFreeSimplicialAction

end RandomThresholds.TriComplex
