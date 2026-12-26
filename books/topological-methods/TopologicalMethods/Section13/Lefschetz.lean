module

public import TopComb.FixedPointTheorems.Overview

/-!
# Section 13: the Lefschetz fixed point theorem

A. Björner, *Topological methods*, (13.2)–(13.5), pp. 1863–1864.

The Lefschetz number of the chapter is the alternating sum of the traces on the *reduced* rational
homology, `Λ(f) = ∑ (-1)ⁱ tr (f | H̃ᵢ(T; ℚ))`; it is `reducedLefschetzNumber ℚ f`. The complexes are
finite and nonempty, and `|f|` is the map of the realizations that is given by a simplicial map `f`.
A face `s` is fixed if `f(s) = s`. In this case `faceSign f s` is the sign of the permutation of the
vertices of `s`, so the orientation of `s` is preserved if it is `1` and reversed if it is `-1`; if
`s` is not fixed, `faceSign f s = 0`.
-/

public section

open CategoryTheory.Limits TauCeti TauCeti.AbstractSimplicialComplex TopComb
open PreAbstractSimplicialComplex (SimplicialMap)
open PreAbstractSimplicialComplex.SimplicialMap (realizationMap_id)
open TopComb.Nerve (fullSub)

namespace TopologicalMethods

section Homotopy

variable {T : Type} [TopologicalSpace T]

/-- **Section 13, homotopy invariance of the Lefschetz number** (p. 1863): homotopic maps have the
same Lefschetz number. -/
theorem section_13_lefschetz_number_homotopic {f g : C(T, T)} (h : f.Homotopic g) :
    reducedLefschetzNumber ℚ f = reducedLefschetzNumber ℚ g :=
  reducedLefschetzNumber_eq_of_homotopic h

/-- **Section 13, the Lefschetz number of a null-homotopic map** (p. 1863): it is `0`. -/
theorem section_13_lefschetz_number_nullhomotopic {f : C(T, T)} (h : f.Nullhomotopic) :
    reducedLefschetzNumber ℚ f = 0 := by
  obtain ⟨x, hx⟩ := h
  exact reducedLefschetzNumber_of_homotopic_const hx

/-- **Section 13, the Lefschetz numbers for a `ℚ`-acyclic space** (p. 1863): if the reduced rational
homology vanishes, all self-maps have the Lefschetz number `0`. -/
theorem section_13_lefschetz_number_acyclic
    (h : ∀ i, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) i).obj (TopCat.of T)))
    (f : C(T, T)) : reducedLefschetzNumber ℚ f = 0 :=
  reducedLefschetzNumber_of_forall_isZero h f

end Homotopy

section Simplicial

variable {V : Type} [DecidableEq V] [Nonempty V] {Δ : AbstractSimplicialComplex V}
  (hfin : Δ.faces.Finite)
  (f : SimplicialMap Δ.toPreAbstractSimplicialComplex
    Δ.toPreAbstractSimplicialComplex)

include hfin

/-- **Formula (13.2)** (the Hopf trace formula, p. 1863): for a simplicial map `f`,
`Λ(f) + 1 = ∑ (-1)ⁱ [φᵢ⁺(f) - φᵢ⁻(f)]`, where `φᵢ⁺(f)` and `φᵢ⁻(f)` are the numbers of the fixed
`i`-dimensional faces whose orientation is preserved and reversed. -/
theorem formula_13_2 : reducedLefschetzNumber ℚ f.realizationMap + 1 =
    ((∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (({s | s ∈ Δ ∧ s.card = i + 1 ∧ faceSign f s = 1}.ncard : ℤ) -
      {s | s ∈ Δ ∧ s.card = i + 1 ∧ faceSign f s = -1}.ncard) : ℤ) : ℚ) :=
  reducedLefschetzNumber_realizationMap_add_one f ℚ hfin

omit [Nonempty V] hfin in
/-- **Formula (13.2), the signs** (p. 1863): `faceSign f s` is not `0` if and only if `f` maps `s`
bijectively onto itself, and then it is the sign of the permutation of the vertices of `s`. -/
theorem formula_13_2_sign (s : Finset V) :
    (faceSign f s ≠ 0 ↔ Set.BijOn f s s) ∧
      ∀ h : Set.BijOn f s s, faceSign f s = Equiv.Perm.sign (h.equiv f) := by
  classical
  have key (h : Set.BijOn f s s) : faceSign f s = Equiv.Perm.sign (h.equiv f) := by
    rw [faceSign_eq_sign h]
    congr 2
  exact ⟨⟨fun h => by_contra fun h' => h (by simp [faceSign, h']), fun h => by simp [key h]⟩, key⟩

/-- **Section 13, maps without fixed faces** (p. 1863): if a simplicial map `f` has no fixed face,
then `Λ(f) = -1`. -/
theorem section_13_no_fixed_face (h : ∀ s ∈ Δ, s.image f ≠ s) :
    reducedLefschetzNumber ℚ f.realizationMap = -1 :=
  reducedLefschetzNumber_realizationMap_eq_neg_one f ℚ hfin h

/-- **Formula (13.5)** (p. 1864): if `f` fixes all vertices of every fixed face, then `Λ(f)` is the
reduced Euler characteristic of the induced subcomplex on the set of the fixed vertices. -/
theorem formula_13_5 (h : ∀ s ∈ Δ, s.image f = s → ∀ v ∈ s, f v = v) :
    reducedLefschetzNumber ℚ f.realizationMap =
      ((fullSub Δ.toPreAbstractSimplicialComplex {v | f v = v}).reducedEulerChar : ℚ) :=
  reducedLefschetzNumber_realizationMap_eq_reducedEulerChar f ℚ hfin h

omit [Nonempty V] hfin in
/-- **Section 13, the fixed subcomplex** (p. 1864): if `f` fixes all vertices of every fixed face,
then the fixed faces are the faces of the induced subcomplex on the set of the fixed vertices. -/
theorem section_13_fixed_subcomplex (h : ∀ s ∈ Δ, s.image f = s → ∀ v ∈ s, f v = v)
    (s : Finset V) :
    s ∈ fullSub Δ.toPreAbstractSimplicialComplex {v | f v = v} ↔ s ∈ Δ ∧ s.image f = s := by
  refine ⟨fun hs => ⟨hs.1, ?_⟩, fun hs => ⟨hs.1, h s hs.1 hs.2⟩⟩
  exact (Finset.image_congr fun v hv => hs.2 hv).trans Finset.image_id

end Simplicial

/-- **Section 13, the Euler–Poincaré formula** (p. 1863): for the identity map, (13.2) says that
`Λ(id)`, the alternating sum of the reduced Betti numbers, is the reduced Euler characteristic. -/
theorem section_13_euler_poincare {V : Type} [Nonempty V] {Δ : AbstractSimplicialComplex V}
    (hfin : Δ.faces.Finite) :
    ∑ᶠ i : ℕ, (-1 : ℚ) ^ i * Module.finrank ℚ
      ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) i).obj (TopCat.of Δ.Realization)) =
        (Δ.toPreAbstractSimplicialComplex.reducedEulerChar : ℚ) := by
  classical
  have h := formula_13_5 hfin (.id _) fun _ _ _ _ _ => SimplicialMap.id_apply _
  have hfull : fullSub Δ.toPreAbstractSimplicialComplex {v | SimplicialMap.id
      Δ.toPreAbstractSimplicialComplex v = v} = Δ.toPreAbstractSimplicialComplex := by
    refine SetLike.ext fun s => ?_
    exact ⟨fun hs => hs.1, fun hs => ⟨hs, fun _ _ => SimplicialMap.id_apply _⟩⟩
  rw [hfull, realizationMap_id] at h
  rw [← h]
  -- the trace of the identity, also in the case of an infinite dimension
  have hid (M : ModuleCat.{0} ℚ) : LinearMap.trace ℚ M LinearMap.id = Module.finrank ℚ M := by
    by_cases hM : Module.Finite ℚ M
    · exact LinearMap.trace_id ℚ M
    · rw [LinearMap.trace_eq_zero_of_not_exists_basis fun ⟨_, ⟨b⟩⟩ => hM (.of_basis b),
        Module.finrank_of_not_finite hM, Nat.cast_zero, LinearMap.zero_apply]
  refine finsum_congr fun i => ?_
  rw [show reducedHomologyMap ℚ i (ContinuousMap.id Δ.Realization) = LinearMap.id from
    congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_id _ _), hid]

/-- **Section 13, order-preserving maps** (p. 1864): `Λ(f) = μ(P^f)` for an order-preserving map `f`
of a finite nonempty poset `P`, where `μ(P^f)` is the value `μ(⊥, ⊤)` of the Möbius function of the
poset of the fixed points of `f` with an additional least and greatest element. -/
theorem section_13_lefschetz_number_poset {P : Type} [PartialOrder P] [Finite P] [Nonempty P]
    [DecidableEq P] (f : P →o P) [LocallyFiniteOrder (WithBot (WithTop {p : P // f p = p}))]
    [DecidableEq (WithBot (WithTop {p : P // f p = p}))] :
    reducedLefschetzNumber ℚ (AbstractSimplicialComplex.orderComplexMap f).realizationMap =
      IncidenceAlgebra.mu ℚ (⊥ : WithBot (WithTop {p : P // f p = p})) ⊤ :=
  reducedLefschetzNumber_orderComplexMap f ℚ

/-- **Theorem 13.3** (Lefschetz's theorem, p. 1863): let `Δ` be a finite nonempty simplicial complex
and `f` a continuous self-map of its realization. If `Λ(f) ≠ -1`, then `f` has a fixed point. -/
theorem theorem_13_3 {V : Type} [Finite V] [Nonempty V] {Δ : AbstractSimplicialComplex V}
    (f : C(Δ.Realization, Δ.Realization)) (hf : reducedLefschetzNumber ℚ f ≠ -1) :
    ∃ x, f x = x := by
  have : Nonempty Δ.Realization := ‹Nonempty V›.map Δ.vertex
  have : CompactSpace Δ.Realization := Δ.compactSpace_realization_iff_finite.2 inferInstance
  exact Δ.isTriangulable_realization.exists_isFixedPt_of_reducedLefschetzNumber_ne_neg_one f hf

/-- **Corollary 13.4 (a)** (p. 1863): every null-homotopic self-map of a compact triangulable space
has a fixed point. -/
theorem corollary_13_4_a {T : Type*} [TopologicalSpace T] [CompactSpace T] (hT : IsTriangulable T)
    (f : C(T, T)) (hf : f.Nullhomotopic) : ∃ x, f x = x := by
  obtain ⟨x, hx⟩ := hf
  exact hT.exists_isFixedPt_of_homotopic_const f hx

/-- **Corollary 13.4 (b)** (p. 1863): every self-map of a nonempty compact triangulable space whose
reduced rational homology vanishes has a fixed point. -/
theorem corollary_13_4_b {T : Type} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (hT : IsTriangulable T)
    (h : ∀ i, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℚ ℚ) i).obj (TopCat.of T)))
    (f : C(T, T)) : ∃ x, f x = x :=
  hT.exists_isFixedPt_of_forall_isZero h f

end TopologicalMethods
