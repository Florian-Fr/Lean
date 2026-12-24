module

public import TopComb.TransformationGroups.BundleGrothendieckGroup.Intertwiners

/-!
# The group `K_G(X)` of a trivial `G`-space

Let the compact group `G` act trivially on `X`. By the isotypic decomposition
`E ≅ ⨁_j Hom_G(V_j, E) ⊗ V_j` of a complex `G`-vector bundle, T. tom Dieck, *Transformation Groups*,
I.(9.5), the homomorphism `tensorGroup : R(G) ⊗ K(X) → K_G(X)`, `[V] ⊗ [F] ↦ [F ⊗ V]`, is injective,
and it is an isomorphism if `X` is compact. Here `R(G) = K_G(point)`.

* `cls_eq_sum_irrepClasses`: `[E] = ∑_j [Hom_G(V_j, E) ⊗ V_j]`, if almost all summands are zero;
* `exists_finset_subsingleton_isotypicPart`: this is the case if `X` is compact;
* `injective_tensorGroup`, `surjective_tensorGroup`, `tensorGroupEquiv`: the statements on `K_G(X)`.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology CategoryTheory Function Representation TauCeti Algebra
open scoped TensorProduct

namespace TopComb

universe u v v' w t

open LinearBundle

/-! ### Vector bundles over a point -/

namespace TopVectorBundle

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Vector bundles over a point with isomorphic fibres are isomorphic. -/
def isoOfPoint {E F : TopVectorBundle.{u, v, w} 𝕜 PUnit}
    (L : E.Fiber PUnit.unit ≃ₗ[𝕜] F.Fiber PUnit.unit) : E ≅ F :=
  isoMk (fun e => ⟨PUnit.unit, L e.2⟩) (by
    obtain ⟨c, hc, hc'⟩ := E.exists_localFrame_fiber PUnit.unit
    obtain ⟨d, hd, hd'⟩ := F.exists_localFrame_fiber PUnit.unit
    have h1 : Continuous fun e : E.Total => c.coord e.proj e.2 :=
      continuousOn_univ.1 (c.continuousOn_coord.mono fun _ _ => hc)
    have h2 : Continuous fun q : PUnit × F.Fiber PUnit.unit =>
        (⟨q.1, d.frame q.1 q.2⟩ : F.Total) :=
      continuousOn_univ.1 (d.continuousOn_frame.mono fun _ _ => ⟨hd, trivial⟩)
    refine (h2.comp ((continuous_const (y := PUnit.unit)).prodMk
      (L.toLinearMap.continuous_of_finiteDimensional.comp h1))).congr fun e => ?_
    refine congrArg (TotalSpace.mk PUnit.unit) ?_
    exact (congrArg (fun v => d.frame _ (L v)) (hc' e.2)).trans
      ((congrArg _ (hd' _).symm).trans (d.frame_coord _ hd _))) fun _ => ⟨L, fun _ => rfl⟩

/-- The class of the product line bundle over a point. -/
def pointLine (𝕜 : Type w) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] :
    IsoClasses.{u, max v w, w} 𝕜 PUnit :=
  cls (product 𝕜 PUnit (ULift.{v} 𝕜))

/-- Every class of vector bundles over a point is a multiple of the class of the product line
bundle. -/
theorem exists_eq_nsmul_pointLine (a : IsoClasses.{u, max v w, w} 𝕜 PUnit) :
    ∃ n : ℕ, a = n • pointLine.{u, v, w} 𝕜 := by
  have h (n : ℕ) : ∃ B : TopVectorBundle.{u, max v w, w} 𝕜 PUnit,
      B.cls = n • pointLine.{u, v, w} 𝕜 ∧ Module.finrank 𝕜 (B.Fiber PUnit.unit) = n := by
    induction n with
    | zero =>
      refine ⟨product 𝕜 PUnit PUnit, ?_, Module.finrank_zero_of_subsingleton (M := PUnit)⟩
      rw [zero_nsmul]
      exact cls_eq_zero _ fun _ => inferInstanceAs (Subsingleton PUnit)
    | succ n ih =>
      obtain ⟨B, hB, hn⟩ := ih
      refine ⟨B.whitneySum (product 𝕜 PUnit (ULift.{v} 𝕜)), ?_, ?_⟩
      · rw [cls_whitneySum, hB, succ_nsmul]; rfl
      · refine (Module.finrank_prod (R := 𝕜) (M := B.Fiber PUnit.unit) (M' := ULift.{v} 𝕜)).trans ?_
        rw [hn, (ULift.moduleEquiv (R := 𝕜) (M := 𝕜)).finrank_eq, Module.finrank_self]
  obtain ⟨F, rfl⟩ := cls_surjective a
  obtain ⟨B, hB, hn⟩ := h (Module.finrank 𝕜 (F.Fiber PUnit.unit))
  exact ⟨_, (cls_eq_cls_iff.2 ⟨isoOfPoint (LinearEquiv.ofFinrankEq _ _ hn.symm)⟩).trans hB⟩

end TopVectorBundle

namespace EquivariantVectorBundle

/-! ### The isotypic decomposition of classes -/

section Decomposition

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x) (E : EquivariantVectorBundle.{u, v, 0, t} ℂ G X)
  {J : Type v'} {models : J → IrrepModel ℂ G}

/-- The evaluation `Hom_G(V, E_x) ⊗ V → E_x` on a fibre of the isotypic part. -/
def isotypicEval (m : IrrepModel ℂ G) (x : X) :
    (E.isotypicPart hX m).Fiber x →ₗ[ℂ] E.Fiber x :=
  homEval m.rep.toRepresentation (E.trivialRep hX x)

/-- The evaluation of `Hom_G(V, E_x) ⊗ V` in `E_x` commutes with the representations of `G`. -/
theorem isotypicEval_trivialRep (m : IrrepModel ℂ G) (x : X) (g : G)
    (t : (E.isotypicPart hX m).Fiber x) :
    E.isotypicEval hX m x ((E.isotypicPart hX m).trivialRep hX x g t) =
      E.trivialRep hX x g (E.isotypicEval hX m x t) :=
  (congrArg _ (trivialRep_tensorIrrep hX (E.homBundle hX m.rep.toRepresentation) m x g t)).trans
    (homEval_lTensor _ _ g t)

/-- For a morphism `T : D → E` the morphism `D ⊕ (Hom_G(V, E) ⊗ V) → E` which is `T` on the first
summand and evaluation on the second one. -/
def addIsotypicPart {D : EquivariantVectorBundle.{u, v, 0, t} ℂ G X} (T : D ⟶ E)
    (m : IrrepModel ℂ G) : D.whitneySum (E.isotypicPart hX m) ⟶ E :=
  homOfFibers hX
    (fun x => (fiberMap T x).coprod (E.isotypicEval hX m x))
    (E.toTopVectorBundle.continuous_add
      (D.whitneySum (E.isotypicPart hX m)).continuous_proj
      ((continuous_total T).comp (D.continuous_sumFst _))
      ((E.continuous_tensorEval hX _).comp (D.continuous_sumSnd (E.isotypicPart hX m))))
    fun x g v => (congrArg₂ (· + ·)
      ((congrArg _ (fst_trivialRep_whitneySum hX D _ x g v)).trans
        (fiberMap_trivialRep hX T x g v.1))
      ((congrArg _ (snd_trivialRep_whitneySum hX D _ x g v)).trans
        (isotypicEval_trivialRep hX E m x g v.2))).trans (map_add _ _ _).symm

/-- The maps of the fibres of `addIsotypicPart`. -/
theorem fiberMap_addIsotypicPart {D : EquivariantVectorBundle.{u, v, 0, t} ℂ G X} (T : D ⟶ E)
    (m : IrrepModel ℂ G) (x : X) (d : D.Fiber x) (t : (E.isotypicPart hX m).Fiber x) :
    fiberMap (addIsotypicPart hX E T m) x (d, t) = fiberMap T x d + E.isotypicEval hX m x t :=
  fiberMap_homOfFibers (E := D.whitneySum (E.isotypicPart hX m)) hX _ _ _ x (d, t)

variable (hm : IsIrrepSkeleton models)

include hm

/-- The partial sums of the isotypic decomposition: for a finite set `s` there is a bundle with the
class `∑_{j ∈ s} [Hom_G(V_j, E) ⊗ V_j]` and a morphism to `E` which is injective on the fibres and
whose image consists of the sums of vectors in the isotypic parts with indices in `s`. -/
theorem exists_partial_isotypicSum [DecidableEq J] (s : Finset J) :
    ∃ (D : EquivariantVectorBundle.{u, v, 0, t} ℂ G X) (T : D ⟶ E),
      D.cls = ∑ j ∈ s, (E.isotypicPart hX (models j)).cls ∧
      ∀ x, Injective (fiberMap T x) ∧ ∀ w, (∃ d, fiberMap T x d = w) ↔
        ∃ a : Π₀ j, IntertwiningMap (models j).rep.toRepresentation (E.trivialRep hX x) ⊗[ℂ]
          EuclideanSpace ℂ (Fin (models j).dim), (∀ j ∉ s, a j = 0) ∧
            isotypicSum (fun j => (models j).rep.toRepresentation) (E.trivialRep hX x) a = w := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨zeroBundle ℂ G X, homOfFibers hX (fun _ => 0)
      ((E.toTopVectorBundle.continuous_zero).comp (zeroBundle ℂ G X).continuous_proj)
      fun x g v => (map_zero _).symm, cls_eq_zero _ fun x => ?_,
      fun x => ⟨fun a b _ => Subsingleton.elim (α := PUnit) a b, fun w => ⟨?_, ?_⟩⟩⟩
    · exact inferInstanceAs (Subsingleton PUnit)
    · rintro ⟨d, rfl⟩
      refine ⟨0, fun _ _ => rfl, ?_⟩
      rw [fiberMap_homOfFibers, map_zero]; rfl
    · rintro ⟨a, ha, rfl⟩
      obtain rfl : a = 0 := DFinsupp.ext fun j => ha j (Finset.notMem_empty j)
      exact ⟨0, by rw [map_zero, map_zero]⟩
  | insert i s hi ih =>
    obtain ⟨D, T, hD, hT⟩ := ih
    refine ⟨D.whitneySum (E.isotypicPart hX (models i)), addIsotypicPart hX E T (models i), ?_,
      fun x => ?_⟩
    · rw [cls_whitneySum, hD, Finset.sum_insert hi, add_comm]
    · have hb := bijective_isotypicSum hm (E.trivialRep hX x) (E.continuous_trivialRep hX x)
      have hv (d : D.Fiber x) (t : (E.isotypicPart hX (models i)).Fiber x) :
          fiberMap (addIsotypicPart hX E T (models i)) x (d, t) = fiberMap T x d +
            homEval (models i).rep.toRepresentation (E.trivialRep hX x) t :=
        fiberMap_addIsotypicPart hX E T (models i) x d t
      have ht (t' : (E.isotypicPart hX (models i)).Fiber x) :
          ∃ t : IntertwiningMap (models i).rep.toRepresentation (E.trivialRep hX x) ⊗[ℂ]
            EuclideanSpace ℂ (Fin (models i).dim), t = t' := ⟨t', rfl⟩
      refine ⟨?_, fun w => ⟨?_, ?_⟩⟩
      · refine (injective_iff_map_eq_zero _).2 ?_
        rintro ⟨d, t'⟩ h
        obtain ⟨t, rfl⟩ := ht t'
        replace h := (hv d t).symm.trans h
        obtain ⟨a, ha, had⟩ := ((hT x).2 _).1 ⟨d, rfl⟩
        have h1 : a + DFinsupp.single i t = 0 := by
          refine hb.1 ?_
          rw [map_add, had, isotypicSum_single, h, map_zero]
        have h2 : t = 0 := by
          have := DFunLike.congr_fun h1 i
          rwa [DFinsupp.add_apply, ha i hi, zero_add, DFinsupp.single_eq_same] at this
        subst h2
        rw [map_zero, add_zero] at h
        exact Prod.ext ((hT x).1 (h.trans (map_zero _).symm)) rfl
      · rintro ⟨⟨d, t'⟩, rfl⟩
        obtain ⟨t, rfl⟩ := ht t'
        obtain ⟨a, ha, had⟩ := ((hT x).2 _).1 ⟨d, rfl⟩
        refine ⟨a + DFinsupp.single i t, fun j hj => ?_, ?_⟩
        · rw [Finset.mem_insert, not_or] at hj
          rw [DFinsupp.add_apply, ha j hj.2, zero_add, DFinsupp.single_eq_of_ne hj.1]
        · rw [map_add, had, isotypicSum_single]
          exact (hv d t).symm
      · rintro ⟨a, ha, rfl⟩
        have h0 (j) (hj : j ∉ s) : a.erase i j = 0 := by
          by_cases hji : j = i
          · rw [hji, DFinsupp.erase_same]
          · rw [DFinsupp.erase_ne hji, ha j (by simp [hj, hji])]
        obtain ⟨d, hd⟩ := ((hT x).2 (isotypicSum (fun j => (models j).rep.toRepresentation)
          (E.trivialRep hX x) (a.erase i))).2 ⟨a.erase i, h0, rfl⟩
        refine ⟨(d, a i), (hv d (a i)).trans ?_⟩
        rw [hd, ← isotypicSum_single (fun j => (models j).rep.toRepresentation), ← map_add,
          DFinsupp.erase_add_single]

/-- **The isotypic decomposition in the monoid of isomorphism classes**:
`[E] = ∑_{j ∈ s} [Hom_G(V_j, E) ⊗ V_j]`, if the bundles `Hom_G(V_j, E) ⊗ V_j` with `j ∉ s` are
zero. -/
theorem cls_eq_sum_irrepClasses (s : Finset J)
    (hs : ∀ j ∉ s, ∀ x, Subsingleton ((E.isotypicPart hX (models j)).Fiber x)) :
    E.cls = ∑ j ∈ s, irrepClasses hX (models j) (homIrrepClasses hX (models j) E.cls) := by
  classical
  obtain ⟨D, T, hD, hT⟩ := exists_partial_isotypicSum hX E hm s
  refine Eq.trans ?_ hD
  refine (cls_eq_cls_iff.2 ⟨isoOfBijective T fun x => ⟨(hT x).1, fun w => ?_⟩⟩).symm
  obtain ⟨a, rfl⟩ :=
    (bijective_isotypicSum hm (E.trivialRep hX x) (E.continuous_trivialRep hX x)).2 w
  exact ((hT x).2 _).2 ⟨a, fun j hj => (hs j hj x).elim _ _, rfl⟩

/-- Over a compact trivial `G`-space only finitely many of the bundles `Hom_G(V_j, E) ⊗ V_j` are
different from zero. -/
theorem exists_finset_subsingleton_isotypicPart [CompactSpace X] :
    ∃ s : Finset J, ∀ j ∉ s, ∀ x, Subsingleton ((E.isotypicPart hX (models j)).Fiber x) := by
  classical
  choose U hU hfin using E.isLocallyFinite_isotypicPart hX hm
  obtain ⟨c, hc⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨c.biUnion fun x => (hfin x).toFinset, fun j hj x => ?_⟩
  by_contra h
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ y ∈ c, U y)
  exact hj (Finset.mem_biUnion.2 ⟨y, hy, (hfin y).mem_toFinset.2
    ⟨x, hxy, not_subsingleton_iff_nontrivial.1 h⟩⟩)

end Decomposition

/-! ### The group `K_G(X)` -/

section KGroup

variable {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (hX : ∀ (g : G) (x : X), g • x = x) {J : Type v'} {models : J → IrrepModel ℂ G}

/-- The class of an irreducible representation, as a `G`-vector bundle over a point. -/
def irrepClass (m : IrrepModel ℂ G) : IsoClasses.{0, v, 0, t} ℂ G PUnit :=
  irrepClasses (fun _ _ => rfl) m (TopVectorBundle.pointLine.{0, v, 0} ℂ)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The product of the class of an irreducible representation `V` and `[F]` is `[F ⊗ V]`. -/
theorem tensorClasses_irrepClass (m : IrrepModel ℂ G)
    (b : TopVectorBundle.IsoClasses.{u, v, 0} ℂ X) :
    tensorClasses hX (irrepClass.{v, t} m) b = irrepClasses hX m b := by
  obtain ⟨F, rfl⟩ := TopVectorBundle.cls_surjective b
  let L : ULift.{v} ℂ ⊗[ℂ] EuclideanSpace ℂ (Fin m.dim) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m.dim) :=
    (TensorProduct.congr ULift.moduleEquiv (.refl ℂ _)).trans (TensorProduct.lid ℂ _)
  let V := tensorIrrep (G := G) (fun _ _ => rfl)
    (TopVectorBundle.product ℂ PUnit.{1} (ULift.{v} ℂ)) m
  refine cls_eq_cls_iff.2 ⟨tensorRepCongr.{u, v, v, 0} hX V.continuous_pointRep
    (continuous_irrepModel m) (.refl F) L fun g t => ?_⟩
  refine (congrArg L (trivialRep_tensorIrrep (G := G) (fun _ _ => rfl)
    (TopVectorBundle.product ℂ PUnit.{1} (ULift.{v} ℂ)) m PUnit.unit g t)).trans ?_
  obtain ⟨t, rfl⟩ : ∃ t' : ULift.{v} ℂ ⊗[ℂ] EuclideanSpace ℂ (Fin m.dim), t' = t := ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul a w => exact ((m.rep.toRepresentation : Representation ℂ G _) g).map_smul a.down w |>.symm
  | add s t hs ht =>
    exact (congrArg L (map_add _ s t)).trans ((map_add L _ _).trans ((congrArg₂ (· + ·) hs ht).trans
      ((map_add _ _ _).symm.trans (congrArg _ (map_add L s t).symm))))

/-- The homomorphism `⨁_j K(X) → R(G) ⊗ K(X)`, `(b_j) ↦ ∑_j [V_j] ⊗ b_j`. -/
def irrepSum (X : Type u) [TopologicalSpace X] (models : J → IrrepModel ℂ G) :
    (J →₀ TopVectorBundle.KGroup.{u, v, 0} ℂ X) →+
      KGroup.{0, v, 0, t} ℂ G PUnit ⊗[ℤ] TopVectorBundle.KGroup.{u, v, 0} ℂ X :=
  Finsupp.liftAddHom fun j => (TensorProduct.mk ℤ _ _
    (GrothendieckAddGroup.of (irrepClass.{v, t} (models j)))).toAddMonoidHom

omit [IsTopologicalGroup G] [CompactSpace G] [MulAction G X] [ContinuousSMul G X] in
/-- The value of `irrepSum` on a family with one entry. -/
theorem irrepSum_single (j : J) (b : TopVectorBundle.KGroup.{u, v, 0} ℂ X) :
    irrepSum X models (Finsupp.single j b) =
      GrothendieckAddGroup.of (irrepClass.{v, t} (models j)) ⊗ₜ b :=
  Finsupp.liftAddHom_apply_single _ j b

variable (hm : IsIrrepSkeleton models)

include hm

omit [MulAction G X] [ContinuousSMul G X] in
/-- `R(G)` is generated by the classes of the irreducible representations; hence every element of
`R(G) ⊗ K(X)` is a sum of tensors `[V_j] ⊗ b_j`. -/
theorem surjective_irrepSum : Surjective (irrepSum.{u, v, v', t} X models) := by
  intro t
  change t ∈ (irrepSum.{u, v, v', t} X models).range
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => exact add_mem hs ht
  | tmul a b =>
    -- The classes `a` with this property form a subgroup, and it contains the classes of bundles.
    let S := (irrepSum.{u, v, v', t} X models).range.comap
      ((TensorProduct.mk ℤ (KGroup.{0, v, 0, t} ℂ G PUnit) _).flip b).toAddMonoidHom
    have h1 (c : IsoClasses.{0, v, 0, t} ℂ G PUnit) : GrothendieckAddGroup.of c ∈ S := by
      obtain ⟨E, rfl⟩ := cls_surjective c
      obtain ⟨s, hs⟩ := exists_finset_subsingleton_isotypicPart (fun _ _ => rfl) E hm
      rw [cls_eq_sum_irrepClasses (fun _ _ => rfl) E hm s hs, map_sum]
      refine sum_mem fun j _ => ?_
      obtain ⟨n, hn⟩ := TopVectorBundle.exists_eq_nsmul_pointLine.{0, v, 0}
        (homIrrepClasses (fun _ _ => rfl) (models j) E.cls)
      rw [hn, map_nsmul, map_nsmul]
      have h : GrothendieckAddGroup.of (irrepClass.{v, t} (models j)) ∈ S :=
        ⟨Finsupp.single j b, irrepSum_single j b⟩
      exact nsmul_mem h n
    have h2 : (QuotientAddGroup.mk' S).comp (AddMonoidHom.id _) = 0 :=
      groupHom_ext fun c => (QuotientAddGroup.eq_zero_iff _).2 (h1 c)
    exact (QuotientAddGroup.eq_zero_iff a).1 (DFunLike.congr_fun h2 a)

/-- The homomorphism `K_G(X) → K(X)`, `[E] ↦ [Hom_G(V_i, E)]`, maps the image of
`∑_j [V_j] ⊗ b_j` to `b_i`. -/
theorem mapGroup_homIrrepClasses_tensorGroup (i : J)
    (f : J →₀ TopVectorBundle.KGroup.{u, v, 0} ℂ X) :
    mapGroup (homIrrepClasses hX (models i)) (tensorGroup hX (irrepSum X models f)) = f i := by
  classical
  refine DFunLike.congr_fun (f := ((mapGroup (homIrrepClasses hX (models i))).comp
    (tensorGroup hX)).comp (irrepSum X models)) (g := Finsupp.applyAddHom i)
    (Finsupp.addHom_ext' fun j => groupHom_ext fun b => ?_) f
  refine (congrArg (fun c => mapGroup (homIrrepClasses hX (models i)) (tensorGroup hX c))
    (irrepSum_single j _)).trans ?_
  rw [tensorGroup_tmul_of, mapGroup_of, tensorClasses_irrepClass]
  refine Eq.trans ?_ (Finsupp.single_apply (a := j) (a' := i)).symm
  split_ifs with h
  · rw [h, homIrrepClasses_irrepClasses_self hX hm]
  · rw [homIrrepClasses_irrepClasses_of_ne hX hm (Ne.symm h), map_zero]

omit hm in
/-- **For a trivial `G`-space `X` the homomorphism `R(G) ⊗ K(X) → K_G(X)` is injective.** -/
theorem injective_tensorGroup : Injective (tensorGroup.{u, v, 0, t} (𝕜 := ℂ) hX) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hm := isIrrepSkeleton_model (𝕜 := ℂ) (G := G)
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨f, rfl⟩ := surjective_irrepSum hm t
  have h : f = 0 := Finsupp.ext fun i => by
    rw [← mapGroup_homIrrepClasses_tensorGroup hX hm i f, ht, map_zero, Finsupp.zero_apply]
  rw [h, map_zero]

omit hm in
/-- **For a compact trivial `G`-space `X` the homomorphism `R(G) ⊗ K(X) → K_G(X)` is surjective.**
-/
theorem surjective_tensorGroup [CompactSpace X] :
    Surjective (tensorGroup.{u, v, 0, t} (𝕜 := ℂ) hX) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hm := isIrrepSkeleton_model (𝕜 := ℂ) (G := G)
  have h1 (c : IsoClasses.{u, v, 0, t} ℂ G X) :
      GrothendieckAddGroup.of c ∈ (tensorGroup.{u, v, 0, t} (𝕜 := ℂ) hX).range := by
    obtain ⟨E, rfl⟩ := cls_surjective c
    obtain ⟨s, hs⟩ := exists_finset_subsingleton_isotypicPart hX E hm
    rw [cls_eq_sum_irrepClasses hX E hm s hs, map_sum]
    refine sum_mem fun j _ => ?_
    rw [← tensorClasses_irrepClass]
    exact ⟨_, tensorGroup_tmul_of hX _ _⟩
  have h2 : QuotientAddGroup.mk' (tensorGroup.{u, v, 0, t} (𝕜 := ℂ) hX).range = 0 :=
    groupHom_ext fun c => (QuotientAddGroup.eq_zero_iff _).2 (h1 c)
  exact fun a => (QuotientAddGroup.eq_zero_iff a).1 (DFunLike.congr_fun h2 a)

omit hm in
/-- **`R(G) ⊗ K(X) ≅ K_G(X)`, `[V] ⊗ [F] ↦ [F ⊗ V]`, for a compact trivial `G`-space `X`.** -/
def tensorGroupEquiv [CompactSpace X] :
    KGroup.{0, v, 0, t} ℂ G PUnit ⊗[ℤ] TopVectorBundle.KGroup.{u, v, 0} ℂ X ≃+
      KGroup.{u, v, 0, t} ℂ G X :=
  .ofBijective (tensorGroup hX) ⟨injective_tensorGroup hX, surjective_tensorGroup hX⟩

omit hm in
/-- The value of `tensorGroupEquiv` is the value of `tensorGroup`. -/
theorem tensorGroupEquiv_apply [CompactSpace X]
    (a : KGroup.{0, v, 0, t} ℂ G PUnit ⊗[ℤ] TopVectorBundle.KGroup.{u, v, 0} ℂ X) :
    tensorGroupEquiv hX a = tensorGroup hX a :=
  rfl

end KGroup

end EquivariantVectorBundle

end TopComb
