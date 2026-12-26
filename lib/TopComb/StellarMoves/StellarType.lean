module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Relabel
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.PL
public import Mathlib.Data.Set.Countable

/-!
# Stellar equivalence of complexes on different vertex types

`PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling` compares two simplicial complexes on
the same vertex type. This file compares finite complexes on arbitrary vertex types.

* `TopComb.StellarMoves.stellarEquivalentUpToRelabeling_map_of_injOn`: two relabelings of the
  vertices of a finite complex in the same type are stellar equivalent up to relabeling.
* `TopComb.StellarMoves.SameStellarType K L`: the images of `K` and `L` in the disjoint union of the
  vertex types are stellar equivalent up to relabeling. This is an equivalence relation on finite
  complexes (`SameStellarType.refl`, `.symm`, `.trans`), it can be tested on arbitrary relabelings
  (`sameStellarType_iff_of_injOn`), and on one vertex type it is
  `StellarEquivalentUpToRelabeling` (`sameStellarType_iff`).
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι κ μ : Type*}

/-- Two relabelings of the vertices of a finite complex are stellar equivalent up to relabeling. -/
theorem stellarEquivalentUpToRelabeling_map_of_injOn [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {f g : ι → κ}
    (hf : {v | ({v} : Finset ι) ∈ K}.InjOn f) (hg : {v | ({v} : Finset ι) ∈ K}.InjOn g) :
    StellarEquivalentUpToRelabeling (K.map f) (K.map g) := by
  classical
  set V : Set ι := {v | ({v} : Finset ι) ∈ K} with hV
  have hVf : V.Finite := by
    have : (fun v : ι => ({v} : Finset ι)) '' V ⊆ K.faces := by
      rintro _ ⟨v, hv, rfl⟩; exact hv
    exact Set.Finite.of_finite_image (hK.subset this) fun a _ b _ h => Finset.singleton_injective h
  obtain ⟨n, hn⟩ := Set.countable_iff_exists_injOn.1 (hVf.image f).countable
  let φ : κ → κ ⊕ ℕ := fun y =>
    if h : ∃ v ∈ V, g v = y then .inl (f h.choose) else if y ∈ f '' V then .inr (n y) else .inl y
  have h1 : ∀ v ∈ V, φ (g v) = .inl (f v) := by
    intro v hv
    have h : ∃ w ∈ V, g w = g v := ⟨v, hv, rfl⟩
    simp only [φ, dite_eq_left h]
    rw [hg h.choose_spec.1 hv h.choose_spec.2]
  have h2 : ∀ y, (¬ ∃ v ∈ V, g v = y) → y ∈ f '' V → φ y = .inr (n y) := by
    intro y h h'
    simp only [φ, dite_eq_right h, ite_eq_left h']
  have h3 : ∀ y, (¬ ∃ v ∈ V, g v = y) → y ∉ f '' V → φ y = .inl y := by
    intro y h h'
    simp only [φ, dite_eq_right h, ite_eq_right h']
  have hφ : Function.Injective φ := by
    intro y z hyz
    by_cases hy : ∃ v ∈ V, g v = y <;> by_cases hz : ∃ v ∈ V, g v = z
    · obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hz
      rw [h1 v hv, h1 w hw] at hyz
      rw [hf hv hw (Sum.inl_injective hyz)]
    · obtain ⟨v, hv, rfl⟩ := hy
      by_cases hz' : z ∈ f '' V
      · rw [h1 v hv, h2 z hz hz'] at hyz; simp at hyz
      · rw [h1 v hv, h3 z hz hz'] at hyz
        exact absurd ⟨v, hv, Sum.inl_injective hyz⟩ hz'
    · obtain ⟨v, hv, rfl⟩ := hz
      by_cases hy' : y ∈ f '' V
      · rw [h1 v hv, h2 y hy hy'] at hyz; simp at hyz
      · rw [h1 v hv, h3 y hy hy'] at hyz
        exact absurd ⟨v, hv, (Sum.inl_injective hyz).symm⟩ hy'
    · by_cases hy' : y ∈ f '' V <;> by_cases hz' : z ∈ f '' V
      · rw [h2 y hy hy', h2 z hz hz'] at hyz
        exact hn hy' hz' (Sum.inr_injective hyz)
      · rw [h2 y hy hy', h3 z hz hz'] at hyz; simp at hyz
      · rw [h3 y hy hy', h2 z hz hz'] at hyz; simp at hyz
      · rw [h3 y hy hy', h3 z hz hz'] at hyz
        exact Sum.inl_injective hyz
  refine .of_common_relabeling ⟨Sum.inl, Sum.inl_injective⟩ ⟨φ, hφ⟩ ?_
  have h : (K.map f).map (Sum.inl : κ → κ ⊕ ℕ) = (K.map g).map φ := by
    rw [map_map, map_map]
    exact map_congr fun v hv => (h1 v hv).symm
  exact h ▸ StellarEquivalent.refl _

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- Two complexes on arbitrary vertex types have the **same stellar type** if their images in the
disjoint union of the vertex types are stellar equivalent up to relabeling. -/
def SameStellarType (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) :
    Prop :=
  StellarEquivalentUpToRelabeling (K.map (Sum.inl : ι → ι ⊕ κ)) (L.map (Sum.inr : κ → ι ⊕ κ))

variable {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {M : PreAbstractSimplicialComplex μ}

/-- The same stellar type can be tested on arbitrary relabelings in a common vertex type. -/
theorem sameStellarType_iff_of_injOn {τ : Type*} [DecidableEq τ] (hK : K.faces.Finite)
    (hL : L.faces.Finite) {f : ι → τ} {g : κ → τ} (hf : {v | ({v} : Finset ι) ∈ K}.InjOn f)
    (hg : {v | ({v} : Finset κ) ∈ L}.InjOn g) :
    SameStellarType K L ↔ StellarEquivalentUpToRelabeling (K.map f) (L.map g) := by
  have hK' : StellarEquivalentUpToRelabeling
      ((K.map (Sum.inl : ι → ι ⊕ κ)).map (Sum.inl : _ → (ι ⊕ κ) ⊕ τ))
      ((K.map f).map (Sum.inr : _ → (ι ⊕ κ) ⊕ τ)) := by
    rw [map_map, map_map]
    exact stellarEquivalentUpToRelabeling_map_of_injOn hK
      (Sum.inl_injective.comp Sum.inl_injective).injOn (Sum.inr_injective.comp_injOn hf)
  have hL' : StellarEquivalentUpToRelabeling
      ((L.map (Sum.inr : κ → ι ⊕ κ)).map (Sum.inl : _ → (ι ⊕ κ) ⊕ τ))
      ((L.map g).map (Sum.inr : _ → (ι ⊕ κ) ⊕ τ)) := by
    rw [map_map, map_map]
    exact stellarEquivalentUpToRelabeling_map_of_injOn hL
      (Sum.inl_injective.comp Sum.inr_injective).injOn (Sum.inr_injective.comp_injOn hg)
  constructor
  · intro h
    exact .of_map Sum.inr_injective ((hK'.symm.trans (h.map _ Sum.inl_injective)).trans hL')
  · intro h
    exact .of_map Sum.inl_injective ((hK'.trans (h.map _ Sum.inr_injective)).trans hL'.symm)

/-- On one vertex type the same stellar type is stellar equivalence up to relabeling. -/
theorem sameStellarType_iff {L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hL : L.faces.Finite) : SameStellarType K L ↔ StellarEquivalentUpToRelabeling K L := by
  rw [sameStellarType_iff_of_injOn hK hL (f := id) (g := id) (injOn_id _) (injOn_id _),
    map_id, map_id]

theorem SameStellarType.refl (hK : K.faces.Finite) : SameStellarType K K :=
  (sameStellarType_iff hK hK).2 (.refl _)

/-- A relabeling does not change the stellar type. -/
theorem sameStellarType_map (hK : K.faces.Finite) {f : ι → κ}
    (hf : {v | ({v} : Finset ι) ∈ K}.InjOn f) : SameStellarType K (K.map f) := by
  have h : (K.map f).faces.Finite := by
    rw [faces_map]; exact hK.image _
  rw [SameStellarType, map_map]
  exact stellarEquivalentUpToRelabeling_map_of_injOn hK Sum.inl_injective.injOn
    (Sum.inr_injective.comp_injOn hf)

theorem SameStellarType.symm (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : SameStellarType K L) : SameStellarType L K :=
  (sameStellarType_iff_of_injOn hL hK Sum.inr_injective.injOn Sum.inl_injective.injOn).2
    (StellarEquivalentUpToRelabeling.symm h)

theorem SameStellarType.trans (hK : K.faces.Finite) (hL : L.faces.Finite) (hM : M.faces.Finite)
    (h : SameStellarType K L) (h' : SameStellarType L M) : SameStellarType K M := by
  have h1 := (sameStellarType_iff_of_injOn hK hL (f := (Sum.inl : ι → ι ⊕ κ ⊕ μ))
    (g := fun x => .inr (.inl x)) Sum.inl_injective.injOn
    (Sum.inr_injective.comp Sum.inl_injective).injOn).1 h
  have h2 := (sameStellarType_iff_of_injOn hL hM (f := fun x => (.inr (.inl x) : ι ⊕ κ ⊕ μ))
    (g := fun x => .inr (.inr x)) (Sum.inr_injective.comp Sum.inl_injective).injOn
    (Sum.inr_injective.comp Sum.inr_injective).injOn).1 h'
  exact (sameStellarType_iff_of_injOn hK hM Sum.inl_injective.injOn
    (Sum.inr_injective.comp Sum.inr_injective).injOn).2 (h1.trans h2)

/-- Complexes of the same stellar type are PL homeomorphic. -/
theorem SameStellarType.plHomeomorphic (h : SameStellarType K L) : PLHomeomorphic K L :=
  ((PLHomeomorphic.relabeling K ⟨Sum.inl, Sum.inl_injective⟩).trans
    (StellarEquivalentUpToRelabeling.plHomeomorphic h)).trans
    (PLHomeomorphic.relabeling L ⟨Sum.inr, Sum.inr_injective⟩).symm

end TopComb.StellarMoves
