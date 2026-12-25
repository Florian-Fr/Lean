module

public import TopComb.Cech.BorelFormulaElementary.DiskRanks
public import TopComb.Cech.BorelFormulaElementary.OrbitFactor

@[expose] public section

/-!
# Lifts from one factor to a product of two groups of prime order

Let `C` and `D` be finite groups, `C` of prime order `p`, and let `C × D` act on a paracompact
Hausdorff finitistic space `X` with a closed invariant subset `A`. Let `F` be the fixed set of `C`,
and suppose that the pair `(F, A ∩ F)` is totally nonhomologous to zero for `D`. Then every class of
`Ȟⁱ_C(F, A ∩ F; ℤ_p)` lifts to `Ȟⁱ_{C × D}(F, A ∩ F; ℤ_p)` (`CechBorel.surjective_groupMap_inl`):
it is a sum of products `a · u` with `a ∈ H^*(BC)`, which lifts along the projection to `C`, and
`u ∈ Ȟ^*(F, A ∩ F)`, which lifts to `Ȟ^*_D(F, A ∩ F)`. If in addition `(X, A)` is totally
nonhomologous to zero for `C`, the `D`-pair `(X/C, (A ∪ F)/C)` is totally nonhomologous to zero
(`CechBorel.totallyNonhomologous_orbitFactor`).
-/

noncomputable section

open CategoryTheory Function TopComb.Smith TopComb.Cech Module
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

variable {p : ℕ} [Fact p.Prime] {C D : Type} [Group C] [Group D] (hC : Nat.card C = p)

section Trivial

variable {U : Type u} [TopologicalSpace U] [T2Space U] [MulAction (C × D) U] [MulAction C U]
  [MulAction D U] (hUC : ∀ (c : C) (u : U), c • u = ((c, 1) : C × D) • u)
  (hUD : ∀ (d : D) (u : U), d • u = ((1, d) : C × D) • u) (hU : ∀ (c : C) (u : U), c • u = u)
  {A : Set U}

omit [T2Space U] in
include hUD hUC hU in
/-- **Classes `a · u` lift**, `a ∈ H^*(BC)` and `u` the restriction of a class of `D`. -/
theorem exists_groupMap_inl_eq_act {q i n : ℕ} (h : q + i = n) (a : HBG.{u} p C q)
    (v : HG p D A i) : ∃ v' : HG p (C × D) A n,
      (groupMap (MonoidHom.inl C D) (f := (id : U → U)) continuous_id (smul_eq_inl_smul hUC)
        (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (subset_refl _) (subset_refl _)
          (Fp.{u} p) n).hom v' = act Set.univ A (trivialCoeff C (Fp.{u} p)) h a
            ((fromBase p A hU i).hom ((toCech (G := D) A (Fp.{u} p) i).hom v)) := by
  have hsnd : ∀ (g : C × D) (u : U), id (g • u) = MonoidHom.snd C D g • id u := fun g u => by
    change g • u = g.2 • u
    rw [hUD]
    refine Eq.trans ?_ (hU g.1 _)
    rw [hUC, smul_smul]
    exact congrArg (· • u) (Prod.ext (mul_one _).symm (one_mul _).symm)
  have hone : ∀ (c : C) (u : U), id (c • u) = (1 : C →* D) c • id u := fun c u =>
    (hU c u).trans (one_smul D u).symm
  have h₁ : (classifyingMap (MonoidHom.inl C D) (Fp.{u} p) q).hom
      ((classifyingMap (MonoidHom.fst C D) (Fp.{u} p) q).hom a) = a :=
    classifyingMap_classifyingMap (MonoidHom.fst_comp_inl).symm _ _ a
  have h₂ : (groupMap (MonoidHom.inl C D) (f := (id : U → U)) continuous_id (smul_eq_inl_smul hUC)
      (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (subset_refl _) (subset_refl _)
        (Fp.{u} p) i).hom ((groupMap (MonoidHom.snd C D) (f := (id : U → U)) continuous_id hsnd
          (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (subset_refl _) (subset_refl _)
            (Fp.{u} p) i).hom v) =
      (fromBase p A hU i).hom ((toCech (G := D) A (Fp.{u} p) i).hom v) := by
    refine (groupMap_groupMap (α := MonoidHom.inl C D) (β := MonoidHom.snd C D)
      (γ := (1 : C →* D)) (f'' := id) _ _ _ _ continuous_id hone
      (MonoidHom.snd_comp_inl).symm rfl _ _ _ _ (subset_refl _) (subset_refl _) _ _ v).trans ?_
    refine Eq.trans ?_ (congrArg (groupMap (1 : C →* PUnit.{1}) (f := (id : U → U)) continuous_id
      (fun g x => hU g x) (A := Set.univ) (A' := Set.univ) (B := A) (B' := A) (subset_refl _)
        (subset_refl _) (Fp.{u} p) i).hom
        ((trivialGroupIso A (Fp.{u} p) i).toLinearEquiv.symm_apply_apply _).symm)
    exact (groupMap_groupMap (α := (1 : C →* PUnit.{1})) (β := (1 : PUnit.{1} →* D))
      (γ := (1 : C →* D)) (f := id) (f' := id) (f'' := id) continuous_id (fun g x => hU g x)
      continuous_id (fun _ u => (one_smul D u).symm) continuous_id hone rfl rfl _ _ _ _
      (subset_refl _) (subset_refl _) _ _ v).symm
  refine ⟨act Set.univ A _ h ((classifyingMap (MonoidHom.fst C D) (Fp.{u} p) q).hom a)
    ((groupMap (MonoidHom.snd C D) (f := (id : U → U)) continuous_id hsnd (A := Set.univ)
      (A' := Set.univ) (B := A) (B' := A) (subset_refl _) (subset_refl _) (Fp.{u} p) i).hom v),
    (groupMap_act _ _ _ _ _ h _ _).trans ?_⟩
  rw [← h₂]
  exact congrArg (fun b => act Set.univ A (trivialCoeff C (Fp.{u} p)) h b _) h₁

include hUD hUC hU hC in
/-- **Classes lift from `C` to `C × D`** where `C` acts trivially and `D` with a pair totally
nonhomologous to zero. -/
theorem surjective_groupMap_inl (hT : TotallyNonhomologous (G := D) p A) (n : ℕ) :
    Surjective (groupMap (MonoidHom.inl C D) (f := (id : U → U)) continuous_id
      (smul_eq_inl_smul hUC) (A := Set.univ) (A' := Set.univ) (B := A) (B' := A)
      (subset_refl _) (subset_refl _) (Fp.{u} p) n).hom := by
  have hw : ∀ m, ∃ w : HBG.{u} p C m, w ≠ 0 := fun m =>
    have := nontrivial_of_finrank_pos (finrank_HBG.{u} p hC m ▸ one_pos)
    exists_ne 0
  choose w hw using hw
  intro y
  obtain ⟨x, rfl⟩ := (bijective_trivialAction p A hC hU w hw n).2 y
  have hs : ∀ i : Fin (n + 1), ∃ v', _ := fun i =>
    have hv := (hT i (x i)).choose_spec
    exists_groupMap_inl_eq_act hUC hUD hU (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (w (n - i))
      (hT i (x i)).choose
  choose v hv using hs
  refine ⟨∑ i, v i, (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => (hv i).trans ?_)⟩
  rw [(hT i (x i)).choose_spec]

end Trivial

variable [Finite D] {X U : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction (C × D) X] [ContinuousConstSMul (C × D) X] [MulAction C X]
  (hXC : ∀ (c : C) (x : X), c • x = ((c, 1) : C × D) • x) [TopologicalSpace U]
  [MulAction (C × D) U] {j : U → X} (hj : Topology.IsClosedEmbedding j)
  (hjE : ∀ (g : C × D) u, j (g • u) = g • j u) (hjF : Set.range j = MulAction.fixedPoints C X)
  [MulAction D U] (hUD : ∀ (d : D) (u : U), d • u = ((1, d) : C × D) • u) {A : Set X}

include hC hj hjE hjF hUD in
/-- **Classes relative to the fixed set of `C` lift from `C` to `C × D`.** -/
theorem surjective_groupMap_inl_union (hX : Finitistic X) (hA : IsClosed A)
    (hA' : ∀ g : C × D, g • A ⊆ A) {n r : ℕ} (hD : IsModCohomologyDisk p X A n)
    (hF : IsModCohomologyDisk p U (j ⁻¹' A) r) (hT : TotallyNonhomologous (G := C) p A)
    (hTD : TotallyNonhomologous (G := D) p (j ⁻¹' A)) (i : ℕ) :
    Surjective (groupMap (MonoidHom.inl C D) (f := (id : X → X)) continuous_id
      (smul_eq_inl_smul hXC) (A := Set.univ) (A' := Set.univ)
      (B := A ∪ Set.range j) (B' := A ∪ Set.range j) (subset_refl _) (subset_refl _)
      (Fp.{u} p) i).hom := by
  have := finite_of_card hC
  have : ContinuousConstSMul C X := ⟨fun c => by
    simpa only [hXC] using continuous_const_smul ((c, 1) : C × D)⟩
  let _ : MulAction C U := MulAction.compHom U (MonoidHom.inl C D)
  have hjC : ∀ (c : C) u, j (c • u) = c • j u := fun c u => (hjE _ u).trans (hXC c _).symm
  have hU : ∀ (c : C) (u : U), c • u = u := fun c u => hj.injective <| (hjC c u).trans
    ((hjF ▸ Set.mem_range_self u : j u ∈ MulAction.fixedPoints C X) c)
  have hAC : ∀ c : C, c • A ⊆ A := by
    rintro c _ ⟨x, hx, rfl⟩
    change c • x ∈ A
    rw [hXC]
    exact hA' _ ⟨x, hx, rfl⟩
  have hBC : ∀ c : C, c • (A ∪ Set.range j) ⊆ A ∪ Set.range j :=
    hjF ▸ smul_union_fixedPoints_subset hAC
  have hB : ∀ g : C × D, g • (A ∪ Set.range j) ⊆ A ∪ Set.range j := by
    rintro g _ ⟨x, hx | ⟨u, rfl⟩, rfl⟩
    exacts [Or.inl (hA' g ⟨x, hx, rfl⟩), Or.inr ⟨g • u, hjE g u⟩]
  cases i with
  | zero =>
    obtain ⟨h₁, h₂⟩ := finrank_HG_union hC hjF hj hU hX hA hAC hD hF hT hBC 0
    rw [ite_eq_right (by omega)] at h₂
    have : Subsingleton (HG p C (A ∪ Set.range j) 0) := finrank_zero_iff.1 h₂
    exact fun y => ⟨0, Subsingleton.elim _ _⟩
  | succ i =>
    intro y
    obtain ⟨y, rfl⟩ := surjective_connecting_union hC hjF hX hA hAC hT hBC i y
    have : T2Space U := hj.isEmbedding.t2Space
    have bC := bijective_groupMap_embedding (G := C) hj hjC hA hAC (Fp.{u} p) i
    have bE := bijective_groupMap_embedding (G := C × D) hj hjE hA hA' (Fp.{u} p) i
    obtain ⟨v, hv⟩ := surjective_groupMap_inl hC (A := j ⁻¹' A) (fun _ _ => rfl) hUD hU hTD i
      ((groupMap (MonoidHom.id C) hj.continuous hjC (A := Set.univ) (B := j ⁻¹' A)
        (A' := A ∪ Set.range j) (B' := A) (fun u _ => Or.inr ⟨u, rfl⟩) (subset_refl _)
          (Fp.{u} p) i).hom y)
    obtain ⟨v, rfl⟩ := bE.2 v
    have hv' : (groupMap (MonoidHom.inl C D) (f := (id : X → X)) continuous_id
        (smul_eq_inl_smul hXC) (A := A ∪ Set.range j)
      (A' := A ∪ Set.range j) (B := A) (B' := A) (subset_refl _) (subset_refl _) (Fp.{u} p) i).hom
          v = y := by
      refine bC.1 (Eq.trans ?_ hv)
      exact (groupMap_groupMap (α := MonoidHom.id C) (β := MonoidHom.inl C D)
        (γ := MonoidHom.inl C D) (f := j) (f' := id) (f'' := j)
        (A'' := A ∪ Set.range j) (B'' := A) _ _ _ _ hj.continuous (fun c u => hjE _ u) rfl rfl
        _ _ _ _ (fun u _ => Or.inr ⟨u, rfl⟩) (subset_refl _) _ _
        v).trans (groupMap_groupMap (α := MonoidHom.inl C D)
        (β := MonoidHom.id (C × D)) (γ := MonoidHom.inl C D) (f := id) (f' := j) (f'' := j)
        (A'' := A ∪ Set.range j) (B'' := A) _ _ _ _ hj.continuous (fun c u => hjE _ u) rfl rfl
        _ _ _ _ (fun u _ => Or.inr ⟨u, rfl⟩) (subset_refl _) _ _
        v).symm
    refine ⟨(cohomologyInConnecting (trivialCoeff (C × D) (Fp.{u} p))
      (Set.subset_univ (A ∪ Set.range j)) (Set.subset_union_left : A ⊆ _) hB i).hom v, ?_⟩
    rw [← hv']
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInConnecting_naturality
      (α := MonoidHom.inl C D) (f := (id : X → X)) (A := Set.univ) (A' := Set.univ)
      (B := A ∪ Set.range j) (B' := A ∪ Set.range j) (C := A) (C' := A) continuous_id
      (smul_eq_inl_smul hXC) (subset_refl _) (subset_refl _) (subset_refl _)
      (CoeffHom.ofTrivial _ LinearMap.id)
      (Set.subset_univ _) Set.subset_union_left hBC (Set.subset_univ _) Set.subset_union_left hB
      i)) v

variable [ContinuousConstSMul C X] [MulAction D (MulAction.orbitRel.Quotient C X)]
  (hD' : ∀ (d : D) (x : X), d • (Quotient.mk (MulAction.orbitRel C X) x) =
      Quotient.mk (MulAction.orbitRel C X) (((1, d) : C × D) • x))
  [ContinuousConstSMul D (MulAction.orbitRel.Quotient C X)]
  [T2Space (MulAction.orbitRel.Quotient C X)]

include hC hXC hj hjE hjF hUD hD' in
/-- **The orbit space of the first factor relative to its fixed set is totally nonhomologous to
zero** for the second factor. -/
theorem totallyNonhomologous_orbitFactor (hX : Finitistic X) (hA : IsClosed A)
    (hA' : ∀ g : C × D, g • A ⊆ A) {n r : ℕ} (hD : IsModCohomologyDisk p X A n)
    (hF : IsModCohomologyDisk p U (j ⁻¹' A) r) (hT : TotallyNonhomologous (G := C) p A)
    (hTD : TotallyNonhomologous (G := D) p (j ⁻¹' A)) :
    TotallyNonhomologous (G := D) p
      (Quotient.mk (MulAction.orbitRel C X) '' (A ∪ Set.range j)) := by
  have := finite_of_card hC
  let π : X → MulAction.orbitRel.Quotient C X := Quotient.mk (MulAction.orbitRel C X)
  have hAC : ∀ c : C, c • A ⊆ A := by
    rintro c _ ⟨x, hx, rfl⟩
    change c • x ∈ A
    rw [hXC]
    exact hA' _ ⟨x, hx, rfl⟩
  have hBC : ∀ c : C, c • (A ∪ Set.range j) ⊆ A ∪ Set.range j :=
    hjF ▸ smul_union_fixedPoints_subset hAC
  have hB : ∀ g : C × D, g • (A ∪ Set.range j) ⊆ A ∪ Set.range j := by
    rintro g _ ⟨x, hx | ⟨u, rfl⟩, rfl⟩
    exacts [Or.inl (hA' g ⟨x, hx, rfl⟩), Or.inr ⟨g • u, hjE g u⟩]
  have hBD : ∀ d : D, d • (π '' (A ∪ Set.range j)) ⊆ π '' (A ∪ Set.range j) := by
    rintro d _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, hB (1, d) ⟨x, hx, rfl⟩, (hD' d x).symm⟩
  have hfree : ∀ x ∉ A ∪ Set.range j, ∀ c : C, c • x = x → c = 1 :=
    hjF ▸ eq_one_of_notMem_fixedPoints hC A
  have hπ : ∀ (c : C) (x : X), π (c • x) = (1 : C →* D) c • π x := fun c x =>
    (Quotient.sound ⟨c, rfl⟩ : π (c • x) = π x).trans (one_smul D (π x)).symm
  intro m y
  have i₁ := (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_fromOrbits (G := C) (A ∪ Set.range j) hBC hfree (Fp.{u} p) m)
  obtain ⟨v, hv⟩ := surjective_groupMap_inl_union hC hXC hj hjE hjF hUD hX hA hA' hD hF hT hTD m
    ((fromOrbits (G := C) (A ∪ Set.range j) (Fp.{u} p) m).hom y)
  obtain ⟨w, hw⟩ := (bijective_orbitFactorMap hXC hD' (A ∪ Set.range j) hB hBD hfree (Fp.{u} p)
    (trivialCoeff D (Fp.{u} p)) m).2 v
  refine ⟨w, i₁.1 (Eq.trans ?_ hv)⟩
  rw [← hw]
  refine (congrArg (groupMap (1 : C →* PUnit.{1}) (f := π) continuous_quotient_mk'
    (fun g _ => Quotient.sound ⟨g, rfl⟩) (Set.subset_univ _) (Set.subset_preimage_image _ _)
      (Fp.{u} p) m).hom
    ((trivialGroupIso _ (Fp.{u} p) m).toLinearEquiv.symm_apply_apply _)).trans ?_
  refine (groupMap_groupMap (β := (1 : PUnit.{1} →* D)) (γ := (1 : C →* D)) (f := π) (f' := id)
    (f'' := π) _ _ continuous_id (fun _ u => (one_smul D u).symm) continuous_quotient_mk' hπ rfl rfl
    _ _ _ _ (Set.subset_univ _) (Set.subset_preimage_image _ _) _ _ w).trans ?_
  exact (groupMap_groupMap (β := MonoidHom.snd C D) (γ := (1 : C →* D)) (f := id) (f' := π)
    (f'' := π) _ _ continuous_quotient_mk' (orbitFactor_smul hXC hD') continuous_quotient_mk' hπ
    (MonoidHom.snd_comp_inl).symm rfl _ _ _ _ (Set.subset_univ _) (Set.subset_preimage_image _ _) _
    _ w).symm

end TopComb.CechBorel
