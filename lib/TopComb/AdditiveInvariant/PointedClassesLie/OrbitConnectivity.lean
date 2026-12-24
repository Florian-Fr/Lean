module

public import TopComb.AdditiveInvariant.PointedClassesLie.IteratedSuspension
public import TopComb.AdditiveInvariant.ProjectiveInjectivity.FreeClass
public import TopComb.GCW.FundamentalWhole

/-!
# Orbit spaces of highly connected free complexes

Let `N` be a normal subgroup of `G` with discrete quotient and `X` a pointed `G`-complex on which
`G` acts freely outside the base point. If the homotopy groups of `X` vanish in the degrees less
than `n`, then so do the reduced homology groups of `X/N`
(`PointedGSpace.subsingleton_reducedHomology_orbit`): the skeleton of dimension `n - 1` is
`G`-contractible in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Limits MulAction unitInterval Function

namespace TopComb

/-- The homology of a pair vanishes if the space can be deformed equivariantly into the subspace,
which is preserved during the deformation. -/
theorem GHomologyTheory.subsingleton_of_deformation {G : Type} [Group G] [TopologicalSpace G]
    (h : GHomologyTheory.{0} G) {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    {A S : SubMulAction G Z} (hAS : A ≤ S) (K : C(I × S, Z)) (h0 : ∀ x, K (0, x) = x)
    (h1 : ∀ x, K (1, x) ∈ A) (hA : ∀ t, ∀ x : S, (x : Z) ∈ A → K (t, x) ∈ A)
    (hK : ∀ t (g : G) x, K (t, g • x) = g • K (t, x)) (q : ℤ)
    (hS : Subsingleton ((h.h q).obj (⟨Z, S⟩ : GTopPair G))) :
    Subsingleton ((h.h q).obj (⟨Z, A⟩ : GTopPair G)) := by
  have hz : ∀ z : (h.h q).obj (⟨Z, A⟩ : GTopPair G), z = 0 := fun z ↦ by
    obtain ⟨w, rfl⟩ := (h.exact_incl_proj hAS q z).1 (Subsingleton.elim _ _)
    let a : GTopPair.within S A ⟶ GTopPair.within A A :=
      ⟨⟨⟨fun x ↦ ⟨K (1, x), h1 x⟩,
        (K.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
        fun g x ↦ Subtype.ext (hK 1 g x)⟩, fun x _ ↦ h1 x⟩
    have hs := h.subsingleton_of_sub_eq_top (GTopPair.within A A) (fun x ↦ x.2) q
    have e : h.map q (GTopPair.withinToPair S A) w =
        h.map q (a ≫ GTopPair.withinToPair A A) w :=
      DFunLike.congr_fun (h.map_eq_of_gHomotopic q ⟨K, h0, fun _ ↦ rfl, hK, hA⟩) w
    refine e.trans ((h.map_map q _ _ w).symm.trans ?_)
    rw [Subsingleton.elim (h.map q a w) 0, map_zero]
  exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

namespace PointedGSpace

section Skeleton

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] {X : PointedGSpace.{0} G}
  [ContinuousSMul G X]

omit [DiscreteTopology G] [ContinuousSMul G X] in
/-- The skeleton as an invariant subset. -/
def skeletonSubMulAction (K : RelGCWComplex G (univ : Set X) {X.pt}) (n : ℕ) : SubMulAction G X :=
  ⟨K.skeletonLT n, fun g _ hx ↦ K.smul_mem_skeletonLT g hx⟩

/-- The homology of `X` relative to the skeleton of dimension `n - 1` vanishes in the degrees less
than `n`. -/
theorem subsingleton_theory_skeleton (K : RelGCWComplex G (univ : Set X) {X.pt}) {n q : ℕ}
    (hq : q < n) : Subsingleton (((integralFixedPointHomology (⊥ : Subgroup G)).h q).obj
      (⟨X, skeletonSubMulAction K n⟩ : GTopPair G)) := by
  have : T2Space X := t2Space_of_complex K
  let L := K.relSkeletonLT n
  let := L.toRelCWComplex
  have h : IsEmpty (L.cell q) := K.isEmpty_cell_relSkeletonLT hq
  have : IsEmpty (RelCWComplex.cell (univ : Set X) q) := ⟨fun i ↦ h.false i.1⟩
  have h0 : ((RelCWComplex.skeletonLT (univ : Set X) 0 : _) : Set X) = K.skeletonLT n := by
    rw [← Nat.cast_zero, L.coe_skeletonLT_toRelCWComplex, L.skeletonLT_zero]
  let P : GTopPair G := ⟨X, skeletonSubMulAction K n⟩
  let ψ : TauCeti.complexBasePair (univ : Set X) ≅ GTopPair.spacePair P :=
    { hom := TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.subset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk _⟩)
        (TopCat.ofHom ⟨fun x ↦ ⟨x.1, h0.superset x.2⟩, continuous_subtype_val.subtype_mk _⟩) rfl
      hom_inv_id := by ext : 2 <;> rfl
      inv_hom_id := by ext : 2 <;> rfl }
  have hz := (TauCeti.isZero_singularHomology_complexBasePair_of_isEmpty_cell (univ : Set X)
    (ModuleCat.of ℤ ℤ) q).of_iso (TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) ψ q).symm
  have := ModuleCat.subsingleton_of_isZero hz
  exact (GTopPair.singularTheoryIso P q).symm.addCommGroupIsoToAddEquiv.injective.subsingleton

end Skeleton

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G}
  [N.Normal] [DiscreteTopology (G ⧸ N)] {X : PointedGSpace.{0} G} [ContinuousSMul G X]

omit [IsTopologicalGroup G] in
/-- **The skeleton of dimension `n - 1` of a free complex is contractible** in the complex if the
homotopy groups vanish in the degrees less than `n`. -/
theorem exists_skeleton_contraction (K : RelGCWComplex G (univ : Set X) {X.pt}) {n : ℕ}
    (hfree : ∀ x : X, x ≠ X.pt → stabilizer G x = ⊥)
    (hX : ∀ k < n, ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) :
    ∃ L : ConeCylinder X → X, ContinuousOn L {p | p.1 ∈ K.skeletonLT n} ∧
      (∀ (g : G), ∀ p : ConeCylinder X, p.1 ∈ K.skeletonLT n → L (g • p) = g • L p) ∧
      (∀ t, L (X.pt, t) = X.pt) ∧ (∀ x, L (x, 0) = X.pt) ∧ ∀ x, L (x, 1) = x := by
  classical
  have : ContinuousSMul G (ConeCylinder X) := ⟨(continuous_smul.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  have : Nonempty X := ⟨X.pt⟩
  let κ (p : ConeCylinder X) : X := if p.2 = 1 then p.1 else X.pt
  have hκ : ContinuousOn κ (ConeCylinder.ends X.pt) :=
    continuousOn_iff_continuous_domRestrict.2
      (ConeCylinder.continuous_glue K.isClosed_base (map (𝟙 X)))
  have hE := (coneCylinderComplex K).isSubcomplex_skeletonLT (n + 1)
  obtain ⟨L, hL, hLG, hLκ⟩ := hE.toRelGCWComplex.exists_extend_of_free (m := n)
    (fun p _ hp ↦ by
      rw [← hfree p.1 fun h ↦ hp (.inl h)]
      ext g
      exact ⟨fun h ↦ congrArg Prod.fst h, fun h ↦ Prod.ext h rfl⟩)
    (inter_eq_right.2 Subset.rfl) (fun k hk y ↦ hX k hk y) κ hκ
    (fun g p _ ↦ by
      change (if p.2 = 1 then g • p.1 else X.pt) = g • (if p.2 = 1 then p.1 else X.pt)
      split_ifs
      · rfl
      · exact (X.smul_pt g).symm)
  have hsub : {p : ConeCylinder X | p.1 ∈ K.skeletonLT n} ⊆
      (coneCylinderComplex K).skeletonLT (n + 1) := fun p hp ↦ .inr hp
  refine ⟨L, hL.mono hsub, fun g p hp ↦ hLG g p (hsub hp), fun t ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hLκ (X.pt, t) (.inl rfl)).trans (ite_self _)
  · exact (hLκ (x, 0) (.inr (.inl rfl))).trans (ite_eq_right (by simp))
  · exact (hLκ (x, 1) (.inr (.inr rfl))).trans (ite_eq_left rfl)

/-- **Orbit spaces of highly connected free complexes**: if the homotopy groups of the free pointed
`G`-complex `X` vanish in the degrees less than `n`, then `H̃_q(X/N) = 0` for `q < n`. -/
theorem subsingleton_reducedHomology_orbit (K : RelGCWComplex G (univ : Set X) {X.pt}) {n : ℕ}
    (hfree : ∀ x : X, x ≠ X.pt → stabilizer G x = ⊥)
    (hX : ∀ k < n, ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) {q : ℕ} (hq : q < n) :
    Subsingleton (reducedHomology (orbit N X) q) := by
  classical
  obtain ⟨L, hL, hLG, hLp, hL0, hL1⟩ := exists_skeleton_contraction K hfree hX
  obtain ⟨K', hK'⟩ := exists_orbitComplex N K
  have hmem {x : X} : orbitMk N x ∈ K'.skeletonLT n ↔ x ∈ K.skeletonLT n := by
    rw [hK' n]
    refine ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ ⟨x, h, rfl⟩⟩
    obtain ⟨a, rfl⟩ := orbitMk_eq_iff.1 h.symm
    exact K.smul_mem_skeletonLT _ hy
  let S := skeletonSubMulAction K' n
  -- the contraction on the orbit space
  let F (p : I × S) : orbit N X := Quotient.lift (s := orbitRel N X)
    (fun x ↦ if x ∈ K.skeletonLT n then orbitMk N (L (x, σ p.1)) else (orbit N X).pt)
    (fun a b hab ↦ by
      obtain ⟨m, rfl⟩ := hab
      have h₁ : (m : G) • b ∈ K.skeletonLT n ↔ b ∈ K.skeletonLT n := by
        rw [← hmem, ← hmem, orbitMk_eq_iff.2 ⟨m, rfl⟩]
      by_cases hb : b ∈ K.skeletonLT n
      · refine (ite_eq_left (h₁.2 hb)).trans (Eq.trans ?_ (ite_eq_left hb).symm)
        exact orbitMk_eq_iff.2 ⟨m, (hLG m (b, σ p.1) hb).symm⟩
      · exact (ite_eq_right (mt h₁.1 hb)).trans (ite_eq_right hb).symm) p.2.1
  have hF (t : I) (x : X) (hx : orbitMk N x ∈ S) : F (t, ⟨orbitMk N x, hx⟩) =
      orbitMk N (L (x, σ t)) := ite_eq_left (hmem.1 hx)
  have hFc : Continuous F := by
    let p : (K.skeletonLT n) × I → S × I := Prod.map (fun x ↦ ⟨orbitMk N x.1, hmem.2 x.2⟩) id
    have hp : IsQuotientMap p := by
      have h₁ : IsOpenMap fun x : K.skeletonLT n ↦ (⟨orbitMk N x.1, hmem.2 x.2⟩ : S) := by
        have h₂ := (isOpenQuotientMap_orbitMk (N := N) (X := X)).isOpenMap.restrictPreimage
          (S : Set (orbit N X))
        let e : K.skeletonLT n ≃ₜ orbitMk N ⁻¹' (S : Set (orbit N X)) :=
          Homeomorph.setCongr (ext fun x ↦ hmem.symm)
        exact h₂.comp e.isOpenMap
      refine (h₁.prodMap IsOpenMap.id).isQuotientMap ?_ ?_
      · exact ((continuous_orbitMk.comp continuous_subtype_val).subtype_mk _).prodMap continuous_id
      · refine Surjective.prodMap (fun z ↦ ?_) surjective_id
        obtain ⟨x, hx⟩ := orbitMk_surjective z.1
        exact ⟨⟨x, hmem.1 (hx ▸ z.2)⟩, Subtype.ext hx⟩
    have hc : Continuous fun z : S × I ↦ F (z.2, z.1) := by
      refine hp.continuous_iff.2 ?_
      have h₁ : Continuous fun z : (K.skeletonLT n) × I ↦ L ((z.1 : X), σ z.2) :=
        hL.comp_continuous (((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_symm.comp continuous_snd))) fun z ↦ z.1.2
      refine (continuous_orbitMk.comp h₁).congr fun z ↦ ?_
      exact (hF z.2 z.1 (hmem.2 z.1.2)).symm
    exact hc.comp continuous_swap
  have hs := (integralFixedPointHomology (⊥ : Subgroup (G ⧸ N))).subsingleton_of_deformation
    (A := ptSub (orbit N X)) (S := S) (fun x hx ↦ K'.base_subset_skeletonLT n hx) ⟨F, hFc⟩
    (fun x ↦ ?_) (fun x ↦ ?_) (fun t x hx ↦ ?_) (fun t g x ↦ ?_) q
    (subsingleton_theory_skeleton K' hq)
  · exact (GTopPair.theoryEquiv (⟨orbit N X, ptSub (orbit N X)⟩ : GTopPair (G ⧸ N))
      q).injective.subsingleton
  · obtain ⟨⟨x⟩, hx⟩ := x
    exact (hF 0 x hx).trans (congrArg (orbitMk N) (by rw [symm_zero, hL1]))
  · obtain ⟨⟨x⟩, hx⟩ := x
    exact (hF 1 x hx).trans (congrArg (orbitMk N) (by rw [symm_one, hL0]))
  · obtain ⟨⟨x⟩, hx'⟩ := x
    obtain rfl : x = X.pt := orbitMk_eq_pt_iff.1 hx
    exact (hF t X.pt hx').trans (congrArg (orbitMk N) (hLp _))
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨⟨x⟩, hx⟩ := x
    exact (hF t (g • x) (S.smul_mem (g : G ⧸ N) hx)).trans ((congrArg (orbitMk N)
      (hLG g (x, σ t) (hmem.1 hx))).trans (congrArg ((g : G ⧸ N) • ·) (hF t x hx).symm))

end PointedGSpace

end TopComb
