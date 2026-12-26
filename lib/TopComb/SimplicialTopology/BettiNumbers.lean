module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import TopComb.KuehnelBounds.RationalBetti
public import TopComb.SimplicialTopology.ReducedHomology

/-!
# Betti numbers of finite simplicial complexes

* `finrank_redHom_int`, `finrank_homology_int`: the rank of the integral homology of a finite
  simplicial complex is the dimension of the homology with coefficients in a field of characteristic
  zero.
* `sum_card_faces_eq_sum_finrank_homology`: **the Euler–Poincaré formula**. For a finite simplicial
  complex the alternating sum of the numbers of faces is the alternating sum of the dimensions of
  the homology with coefficients in an arbitrary field.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti Finsupp Module

namespace TopComb.SimplicialTopology

open SetChain FaceRingLocalCohomology KuehnelBounds

section Rank

variable {V W R : Type*} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

theorem finrank_map_add_finrank_inf_ker_of_isDomain (U : Submodule R V) [Module.Finite R U]
    (f : V →ₗ[R] W) :
    finrank R (U.map f) + finrank R (U ⊓ LinearMap.ker f : Submodule R V) = finrank R U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h

end Rank

section Betti

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The rank of the group of boundaries is the rank of the integral boundary matrix. -/
theorem finrank_map_bd_eq_rank [Fintype α] (T : Set (Finset α)) [Fintype T] :
    finrank R ((Finsupp.supported R R T).map (bd R)) =
      ((intBoundaryMatrix T).map (Int.cast : ℤ → R)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Finsupp.supported_eq_span_single, Submodule.map_span]
  let e := Finsupp.linearEquivFunOnFinite R R (Finset α)
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_span, ← Set.image_comp, ← Set.image_comp,
    Set.image_eq_range]
  refine congrArg (fun s : Set (Finset α → R) => finrank R (Submodule.span R s))
    (congrArg Set.range (funext fun s => funext fun t => ?_))
  change bd R (Finsupp.single s.1 1) t = _
  rw [bd_single_one, bdFace_apply]
  simp only [intBoundaryMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.col_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sgn]

variable [IsDomain R] [IsNoetherianRing R]

/-- The rank of the reduced homology in terms of the numbers of faces and the ranks of the boundary
matrices. -/
theorem finrank_redHom_add [Finite α] {S : Set (Finset α)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ) :
    finrank R (RedHom R S d) + finrank R ((Finsupp.supported R R (faces S (d + 2))).map (bd R)) +
      finrank R ((Finsupp.supported R R (faces S (d + 1))).map (bd R)) =
        (faces S (d + 1)).ncard := by
  have hfin (T : Set (Finset α)) : Module.Finite R (Finsupp.supported R R T) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp T).symm
  have hU := hfin (faces S (d + 1))
  have h1 := finrank_map_add_finrank_inf_ker_of_isDomain (R := R)
    (Finsupp.supported R R (faces S (d + 1))) (bd R)
  have h2 : finrank R (Finsupp.supported R R (faces S (d + 1))) = (faces S (d + 1)).ncard :=
    (finrank_eq_nat_card_basis ⟨Finsupp.supportedEquivFinsupp _⟩).trans (Nat.card_coe_set_eq _)
  have h3 : finrank R (RedHom R S d) + finrank R (boundaries R S d) =
      finrank R (cycles R S d) := by
    have : Module.Finite R (cycles R S d) := by
      have := hfin (faces S (d + 1))
      have hle : cycles R S d ≤ Finsupp.supported R R (faces S (d + 1)) := inf_le_left
      exact Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    have hle : boundaries R S d ≤ cycles R S d := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨supp_bd R hS hc, bd_bd R c⟩
    have h := finrank_map_add_finrank_inf_ker_of_isDomain (cycles R S d) (boundaries R S d).mkQ
    rwa [Submodule.ker_mkQ, inf_eq_right.2 hle] at h
  have h4 : finrank R (boundaries R S d) =
      finrank R ((Finsupp.supported R R (faces S (d + 2))).map (bd R)) := rfl
  have h5 : finrank R (cycles R S d) =
      finrank R (Finsupp.supported R R (faces S (d + 1)) ⊓ LinearMap.ker (bd R) :
        Submodule R (Finset α →₀ R)) := rfl
  omega

/-- **Betti numbers.** The rank of the reduced integral homology of a finite complex is the
dimension of the homology with coefficients in a field of characteristic zero. -/
theorem finrank_redHom_int [Finite α] (F : Type*) [Field F] [CharZero F] {S : Set (Finset α)}
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ) :
    finrank ℤ (RedHom ℤ S d) = finrank F (RedHom F S d) := by
  have h1 := finrank_redHom_add ℤ hS d
  have h2 := finrank_redHom_add F hS d
  have key (T : Set (Finset α)) : finrank ℤ ((Finsupp.supported ℤ ℤ T).map (bd ℤ)) =
      finrank F ((Finsupp.supported F F T).map (bd F)) := by
    have := Fintype.ofFinite α
    have := Fintype.ofFinite T
    rw [finrank_map_bd_eq_rank, finrank_map_bd_eq_rank, rank_map_intCast_of_charZero]
    congr 1
  rw [key, key] at h1
  omega

end Betti

section Homology

variable {α : Type} [LinearOrder α] [Finite α] (K : AbstractSimplicialComplex α)

theorem finrank_homology_int (F : Type) [Field F] [CharZero F] (i : ℕ) :
    finrank ℤ ((orderedSimplicialChainComplex K ℤ).homology i) =
      finrank F ((orderedSimplicialChainComplex K F).homology i) := by
  rcases i with _ | i
  · obtain ⟨e₁⟩ := nonempty_homology_zero_equiv ℤ K
    obtain ⟨e₂⟩ := nonempty_homology_zero_equiv F K
    have : Finite (VertexComponents.Components K) := Quot.finite _
    have := Fintype.ofFinite (VertexComponents.Components K)
    rw [e₁.finrank_eq, e₂.finrank_eq, finrank_finsupp_self, finrank_finsupp_self]
  · obtain ⟨e₁⟩ := nonempty_homology_succ_equiv ℤ K i
    obtain ⟨e₂⟩ := nonempty_homology_succ_equiv F K i
    rw [e₁.finrank_eq, e₂.finrank_eq, ← (reducedHomologyEquiv ℤ _ (i + 1)).finrank_eq,
      ← (reducedHomologyEquiv F _ (i + 1)).finrank_eq]
    exact finrank_redHom_int F augFaces_down (i + 1)

omit [Finite α] in
/-- The homology vanishes above the dimension of the complex. -/
theorem subsingleton_homology_of_card_le (R : Type) [CommRing R] {d i : ℕ}
    (hK : ∀ s ∈ K, s.card ≤ d + 1) (hi : d < i) :
    Subsingleton ((orderedSimplicialChainComplex K R).homology i) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨e⟩ := nonempty_homology_succ_equiv R K i
  have := subsingleton_reducedHomology_of_card_lt (R := R) (K := K.toPreAbstractSimplicialComplex)
    (j := i + 2) (by omega) fun s hs => (hK s hs).trans_lt (by omega)
  exact e.toEquiv.subsingleton

/-- **The Euler–Poincaré formula**: for a finite simplicial complex of dimension at most `d` the
alternating sum of the numbers of faces is the alternating sum of the dimensions of the homology
groups with coefficients in a field. -/
theorem sum_card_faces_eq_sum_finrank_homology (k : Type) [Field k] (d : ℕ)
    (hK : ∀ s ∈ K, s.card ≤ d + 1) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (K.faceCount i : ℤ) =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i *
        finrank k ((orderedSimplicialChainComplex K k).homology i) := by
  have hfin : K.faces.Finite := Set.toFinite _
  have : Finite (SetLike.Face K) := hfin
  rw [← AbstractSimplicialComplex.eulerChar_eq_sum_faceCount hfin hK]
  have h : K.eulerChar = TauCeti.eulerChar K.Realization := by
    rw [eulerChar_realization, AbstractSimplicialComplex.eulerChar_def,
      PreAbstractSimplicialComplex.eulerChar_def]
    rfl
  rw [h, TauCeti.eulerChar_eq_finsum_finrank_singularHomology K.Realization k]
  have h' (i : ℕ) : finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj (TopCat.of K.Realization)) =
        finrank k ((orderedSimplicialChainComplex K k).homology i) :=
    (orderedSimplicialHomologyIsoSingularHomology K k i).toLinearEquiv.finrank_eq.symm
  simp only [h']
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra hd
  have := subsingleton_homology_of_card_le K k hK (i := i) (by simpa using hd)
  exact hi (by simp [Module.finrank_zero_of_subsingleton])

end Homology

end TopComb.SimplicialTopology
