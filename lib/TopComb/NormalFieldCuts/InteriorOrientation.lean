module

public import TopComb.InvolutionSignature.FundamentalFunctional
public import TopComb.CircleBoundaryIndex.CollarCohomology

/-!
# The orientation of the interior

Let `W` be a compact space with a collar of the closed set `A`, let the manifold `X` be the
complement of `A`, with the embedding `e : X → W`, and let `w ∈ Hₙ(W, A; ℤ)` be a class that is a
generator of the local homology at each point outside of `A`.

* `TopComb.NormalFieldCuts.exists_orientation_of_compact`: orientations of a manifold from classes
  along the compact subsets;
* `TopComb.NormalFieldCuts.IsRestrictedOrientation`: the orientation of `X` is given by `w`;
* `TopComb.NormalFieldCuts.exists_isRestrictedOrientation`: there is such an orientation;
* `TopComb.NormalFieldCuts.IsRestrictedOrientation.comap_eq`: an involution of `W` that preserves
  `w` preserves the orientation of `X`;
* `TopComb.NormalFieldCuts.IsRestrictedOrientation.endFunctional_eq`: the evaluation on the
  fundamental class of `X` is the evaluation on `w`;
* `TopComb.NormalFieldCuts.twistForm`: the form `(a, b) ↦ μ(a ⌣ T^*b)` on `Hᵐ(X, A)`;
* `TopComb.NormalFieldCuts.IsRestrictedOrientation.quadIndex_totalForm`: the form of the involution
  on the interior, for cut data, and the form of the involution of `(W, A)` have the same index.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Metric Topology TauCeti Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature

namespace TopComb.NormalFieldCuts

section Orientation

variable {X E : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X] {n : ℕ}

/-- **Orientations from classes along compact sets**: a family of local orientations is an
orientation if it is given along each compact set by one class. -/
theorem exists_orientation_of_compact (s : ∀ x : X, LocalOrientation X x n)
    (hs : ∀ K : Set X, IsCompact K → ∃ γ : localHomology (A := ModuleCat.{0} ℤ) intObj K n,
      ∀ x (hx : x ∈ K), localHomologyRestriction intObj (singleton_subset_iff.2 hx) n γ =
        (s x).val) : ∃ o : HomologicalOrientation X E n, ∀ x, o x = s x := by
  have hball : ∀ a : X, ∃ r, 0 < r ∧ closedBall (chartAt E a a) r ⊆ (chartAt E a).target :=
    fun a => nhds_basis_closedBall.mem_iff.1
      ((chartAt E a).open_target.mem_nhds (mem_chart_target E a))
  choose r hr hrt using hball
  let U : X → Set X := fun a => (chartAt E a).symm '' ball (chartAt E a a) (r a)
  have hU : ∀ x, ∃ a, U a ∈ 𝓝 x := fun x => ⟨x, by
    have h1 := (chartAt E x).symm.image_mem_nhds (mem_chart_target E x)
      (ball_mem_nhds (chartAt E x x) (hr x))
    rwa [(chartAt E x).left_inv (mem_chart_source E x)] at h1⟩
  have hpatch : ∀ (a : X) {x y : X} (γ : Path x y), (∀ t, γ t ∈ U a) →
      localHomologyTransport (A := ModuleCat.{0} ℤ) intObj X E n
        (Path.Homotopic.Quotient.mk γ : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y)
          (s x).val = (s y).val := fun a x y γ hγ => by
    let K := closedBall (chartAt E a a) (r a)
    have hγK : ∀ t, γ t ∈ (chartAt E a).symm '' K := fun t =>
      image_mono ball_subset_closedBall (hγ t)
    obtain ⟨β, hβ⟩ := hs _ ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E a).symm.continuousOn.mono (hrt a)))
    have h1 := localHomologyRestriction_comp_localHomologyTransport (A := ModuleCat.{0} ℤ) intObj
      (chartAt E a) (convex_closedBall _ _) (isCompact_closedBall _ _) (hrt a) γ hγK n
    have h2 := ConcreteCategory.congr_hom h1 β
    rw [ConcreteCategory.comp_apply, hβ x (γ.source ▸ hγK 0)] at h2
    exact h2.trans (hβ y (γ.target ▸ hγK 1))
  let G : Subgroupoid (FundamentalGroupoid X) :=
    { arrows c d := {f | localHomologyTransport (A := ModuleCat.{0} ℤ) intObj X E n f
        (s c.as).val = (s d.as).val}
      inv {c d f} hf := by
        have h1 : localHomologyTransport (A := ModuleCat.{0} ℤ) intObj X E n f (s c.as).val =
          (s d.as).val := hf
        change localHomologyTransport (A := ModuleCat.{0} ℤ) intObj X E n _ (s d.as).val = _
        rw [← h1, ← ConcreteCategory.comp_apply, ← localHomologyTransport_comp]
        simp
      mul {c d e f} hf {g} hg := by
        change localHomologyTransport (A := ModuleCat.{0} ℤ) intObj X E n _ (s c.as).val = _
        rw [localHomologyTransport_comp, ConcreteCategory.comp_apply]
        exact (congrArg _ hf).trans hg }
  have hG : G = ⊤ := by
    rw [eq_top_iff, ← FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (U := U) hU]
    refine iSup_le fun a => ?_
    rw [Subgroupoid.im, Subgroupoid.map_le_iff_le_comap]
    rintro ⟨⟨x⟩, ⟨y⟩, g⟩ -
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    exact hpatch a (γ.map continuous_subtype_val) fun t => (γ t).2
  refine ⟨⟨s, fun {x y} f => Subtype.ext ?_⟩, fun x => rfl⟩
  have hf : f ∈ G.arrows x y := hG ▸ trivial
  exact (coe_localOrientationTransport X E n f _).trans hf

end Orientation

section Push

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z}

/-- The maps of homology are functorial. -/
theorem pairPush_pairPush (f : C(X, Y)) (hf : MapsTo f A B) (g : C(Y, Z)) (hg : MapsTo g B C)
    (n : ℕ) (w : PairHomology X A n) :
    pairPush g hg n (pairPush f hf n w) = pairPush (g.comp f) (hg.comp hf) n w := by
  have h1 : pairPush f hf n ≫ pairPush g hg n = pairPush (g.comp f) (hg.comp hf) n := by
    unfold pairPush
    rw [← TopPair.singularHomologyMap_comp]
    exact congrArg (TopPair.singularHomologyMap · intObj n)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl)
  exact ConcreteCategory.congr_hom h1 w

theorem pairPush_congr {f g : C(X, Y)} (h : f = g) (hf : MapsTo f A B) (hg : MapsTo g A B)
    (n : ℕ) : pairPush f hf n = pairPush g hg n := by
  subst h
  rfl

/-- Homotopy invariance. -/
theorem pairPush_eq_of_homotopy {f g : C(X, Y)} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : f.Homotopy g) (hH : ∀ t, ∀ x ∈ A, H (t, x) ∈ B) (n : ℕ) :
    pairPush f hf n = pairPush g hg n :=
  (TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom f) (g₁ := TopCat.ofHom g) H
    hH).congr_singularHomologyMap intObj n

theorem mapsTo_compl_singleton {f : C(X, Y)} (hf : Function.Injective f) (x : X) :
    MapsTo f {x}ᶜ {f x}ᶜ := fun _ hz h => hz (hf h)

theorem mapsTo_id_compl_singleton {K : Set X} {x : X} (hx : x ∈ K) :
    MapsTo (ContinuousMap.id X) Kᶜ {x}ᶜ :=
  compl_subset_compl.2 (singleton_subset_iff.2 hx)

theorem localHomologyRestriction_pairPush {f : C(X, Y)} {K : Set Y} (hf : MapsTo f A Kᶜ) {y : Y}
    (hy : y ∈ K) (hf' : MapsTo f A {y}ᶜ) {n : ℕ} (w : PairHomology X A n) :
    localHomologyRestriction intObj (singleton_subset_iff.2 hy) n (pairPush f hf n w) =
      pairPush f hf' n w := by
  rw [localHomologyRestriction_def]
  exact pairPush_pairPush f hf (.id Y) (mapsTo_id_compl_singleton hy) n w

/-- Excision for open embeddings. -/
theorem bijective_pairPush [T1Space Y] {f : C(X, Y)} (hf : IsOpenEmbedding f) (x : X) (n : ℕ) :
    Function.Bijective (pairPush f (mapsTo_compl_singleton hf.injective x) n) := by
  have h1 := isIso_localHomologyMap (A := ModuleCat.{0} ℤ) intObj f hf (S := {x}) (T := {f x})
    (by rw [← image_singleton, hf.injective.preimage_image]) isClosed_singleton
    (singleton_subset_iff.2 (mem_range_self x)) n
  rw [localHomologyMap_def] at h1
  exact (ConcreteCategory.isIso_iff_bijective _).1 h1

/-- The correspondence of the local orientations under an open embedding. -/
theorem pairPush_localOrientation [T1Space Y] {f : X → Y} (hf : IsOpenEmbedding f) (x : X) {n : ℕ}
    (z : LocalOrientation X x n) :
    pairPush ⟨f, hf.continuous⟩ (mapsTo_compl_singleton hf.injective x) n z.val =
      (hf.localOrientationEquiv x n z).val := by
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_def]
  rfl

end Push

section Collar

variable {W S X : Type} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace X]
  {n : ℕ} {A : Set W} {e : X → W}

theorem mapsTo_id_compl {x : W} (hx : x ∉ A) : MapsTo (ContinuousMap.id W) A {x}ᶜ :=
  fun _ hy h => hx (h ▸ hy)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X]

/-- **The orientation of an open subset given by a relative class**: the embedding `e : X → W` with
the image `W ∖ A` carries the local orientation of `X` at `x` to the image of the class
`w ∈ Hₙ(W, A; ℤ)` in the local homology of `W` at `e(x)`. -/
def IsRestrictedOrientation (he : IsOpenEmbedding e) (hA : ∀ x, e x ∉ A) (w : PairHomology W A n)
    (o : HomologicalOrientation X E n) : Prop :=
  ∀ x, pairPush ⟨e, he.continuous⟩ (mapsTo_compl_singleton he.injective x) n (o x).val =
    pairPush (.id W) (mapsTo_id_compl (hA x)) n w

variable [T1Space W] {he : IsOpenEmbedding e} {hA : ∀ x, e x ∉ A} {w : PairHomology W A n}

/-- **An involution that preserves the class `w`** preserves the orientation. -/
theorem IsRestrictedOrientation.comap_eq {o : HomologicalOrientation X E n}
    (ho : IsRestrictedOrientation he hA w o) {T : C(W, W)} (hT : IsOpenEmbedding T)
    (hTA : MapsTo T A A) (hw : pairPush T hTA n w = w) {T' : C(X, X)} (hT' : IsOpenEmbedding T')
    (hTT : ∀ x, e (T' x) = T (e x)) : o.comap hT' = o := by
  let ec : C(X, W) := ⟨e, he.continuous⟩
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  have h1 : pairPush T' (mapsTo_compl_singleton hT'.injective x) n (o.comap hT' x).val =
      (o (T' x)).val :=
    (pairPush_localOrientation hT' x _).trans
      (congrArg Subtype.val (HomologicalOrientation.localOrientationEquiv_comap_apply o hT' x))
  refine (bijective_pairPush (f := ⟨e, he.continuous⟩) he x n).1
    ((bijective_pairPush hT (e x) n).1 ?_)
  rw [ho x, pairPush_pairPush, pairPush_pairPush]
  have h2 := congrArg (pairPush ec (mapsTo_compl_singleton he.injective (T' x)) n) h1
  rw [pairPush_pairPush, ho (T' x)] at h2
  have h3 : ∀ z (hz : z = T (e x)) (hzA : z ∉ A)
      (hz1 : MapsTo (ec.comp T') {x}ᶜ {z}ᶜ)
      (hz2 : MapsTo (T.comp ec) {x}ᶜ {T (e x)}ᶜ)
      (hz3 : MapsTo (T.comp (.id W)) A {T (e x)}ᶜ),
      pairPush (ec.comp T') hz1 n (o.comap hT' x).val = pairPush (.id W) (mapsTo_id_compl hzA) n w →
      pairPush (T.comp ec) hz2 n (o.comap hT' x).val = pairPush (T.comp (.id W)) hz3 n w := by
    rintro _ rfl hzA hz1 hz2 hz3 h
    have h4 : ec.comp T' = T.comp ec := ContinuousMap.ext hTT
    have h5 : pairPush (.id W) (mapsTo_id_compl hzA) n (pairPush T hTA n w) =
      pairPush (T.comp (.id W)) hz3 n w := pairPush_pairPush _ _ _ _ _ _
    rw [← h5, hw, ← h]
    exact ConcreteCategory.congr_hom (pairPush_congr h4.symm _ _ n) _
  exact h3 _ (hTT x) (hA _) _ _ _ h2

variable [CompactSpace W] [Nonempty X] (c : ClosedCollar W S) (he)
  (hr : range e = {x | 0 < c.dist x})
  (hb : c.boundary = A)

omit [TopologicalSpace X] [T2Space X] [T1Space W] [CompactSpace W] [Nonempty X] in
include hr hb in
theorem notMem_of_collar (x : X) : e x ∉ A := by
  subst hb
  exact fun h => (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x}).ne' h

omit [T2Space X] [T1Space W] [CompactSpace W] in
include hb in
/-- The image of `w` under the map that pushes the boundary into the interior. -/
theorem pairPush_squeeze {x : X} (hx : c.size ≤ c.dist (e x))
    (h1 : MapsTo (c.squeeze he hr) A {x}ᶜ) (h2 : e x ∉ A) :
    pairPush ⟨e, he.continuous⟩ (mapsTo_compl_singleton he.injective x) n
      (pairPush (c.squeeze he hr) h1 n w) = pairPush (.id W) (mapsTo_id_compl h2) n w := by
  subst hb
  rw [pairPush_pairPush]
  let g : C(W, W) := (⟨e, he.continuous⟩ : C(X, W)).comp (c.squeeze he hr)
  have hg : ∀ x, g x = c.pushIn (1, x) := c.apply_squeeze he hr
  let H : (ContinuousMap.id W).Homotopy g :=
    { toFun := c.pushIn
      continuous_toFun := c.continuous_pushIn
      map_zero_left := c.pushIn_zero
      map_one_left := fun x => (hg x).symm }
  refine (ConcreteCategory.congr_hom (pairPush_eq_of_homotopy (mapsTo_id_compl h2) _ H
    (fun t z hz h => ?_) n) w).symm
  have h3 : c.dist (c.pushIn (t, z)) < c.size := by
    rw [c.dist_pushIn, show c.dist z = 0 from hz]
    exact max_lt c.size_pos ((mul_le_of_le_one_left (half_pos c.size_pos).le t.2.2).trans_lt
      (half_lt_self c.size_pos))
  have h4 : c.pushIn (t, z) = e x := h
  rw [h4] at h3
  exact not_lt.2 hx h3

omit [T2Space X] [T1Space W] in
include hb in
theorem mapsTo_squeeze_compl {x : X} (hx : c.size ≤ c.dist (e x)) :
    MapsTo (c.squeeze he hr) A {x}ᶜ := by
  subst hb
  intro z hz h
  have h1 : c.squeeze he hr z = x := h
  have h2 : c.dist (e (c.squeeze he hr z)) < c.size := c.mapsTo_squeeze he hr hz
  rw [h1] at h2
  exact not_lt.2 hx h2

include hb in
/-- **The fundamental classes of the interior along compact sets** are the images of the class `w`
under the map that pushes the boundary into the interior. -/
theorem IsRestrictedOrientation.pairPush_squeeze_eq (hn : finrank ℝ E = n)
    {o : HomologicalOrientation X E n} (ho : IsRestrictedOrientation he hA w o)
    {K : Set X} (hK : IsCompact K) (hKc : ∀ x ∈ K, c.size ≤ c.dist (e x))
    (h : MapsTo (c.squeeze he hr) A Kᶜ) :
    pairPush (c.squeeze he hr) h n w = o.fundamentalClassOn hn hK := by
  refine o.eq_fundamentalClassOn hn hK fun x hx =>
    (bijective_pairPush (f := ⟨e, he.continuous⟩) he x n).1 ?_
  rw [ho x, ← pairPush_squeeze he c hr hb (hKc x hx)
    (mapsTo_squeeze_compl he c hr hb (hKc x hx)) (hA x)]
  exact congrArg _ (localHomologyRestriction_pairPush h hx _ w)

/-- **The orientation of the interior.** If `w ∈ Hₙ(W, A; ℤ)` is a generator of the local homology
at each point outside of `A`, then it gives an orientation of `W ∖ A`. -/
theorem exists_isRestrictedOrientation
    (hw : ∀ x (hx : x ∉ A), IsLocalOrientation x n (pairPush (.id W) (mapsTo_id_compl hx) n w)) :
    ∃ o : HomologicalOrientation X E n,
      IsRestrictedOrientation he (notMem_of_collar c hr hb) w o := by
  have hA := notMem_of_collar c hr hb
  let s : ∀ x : X, LocalOrientation X x n := fun x =>
    (he.localOrientationEquiv x n).symm ⟨_, hw (e x) (hA x)⟩
  have hs : ∀ x, pairPush ⟨e, he.continuous⟩ (mapsTo_compl_singleton he.injective x) n (s x).val =
      pairPush (.id W) (mapsTo_id_compl (hA x)) n w := fun x =>
    (pairPush_localOrientation he x _).trans (congrArg Subtype.val
      ((he.localOrientationEquiv x n).apply_symm_apply ⟨_, hw (e x) (hA x)⟩))
  obtain ⟨o, ho⟩ := exists_orientation_of_compact (E := E) s fun K hK => by
    obtain ⟨ε, hε, hεc, hKε⟩ : ∃ ε, 0 < ε ∧ ε ≤ c.size ∧ ∀ x ∈ K, ε ≤ c.dist (e x) := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨c.size, c.size_pos, le_rfl, fun x hx => hx.elim⟩
      · obtain ⟨x, hx, h1⟩ := hK.exists_isMinOn hne
          (c.continuous_dist.comp he.continuous).continuousOn
        have h2 : 0 < c.dist (e x) := (hr ▸ mem_range_self x : e x ∈ {x | 0 < c.dist x})
        exact ⟨min c.size (c.dist (e x)), lt_min c.size_pos h2, min_le_left _ _,
          fun y hy => (min_le_right _ _).trans (h1 hy)⟩
    let c' := c.shrink hε hεc
    have hb' : c'.boundary = A := hb
    have h3 : MapsTo (c'.squeeze he hr) A Kᶜ := fun z hz h =>
      mapsTo_squeeze_compl he c' hr hb' (hKε _ h) hz rfl
    refine ⟨pairPush (c'.squeeze he hr) h3 n w, fun x hx =>
      (bijective_pairPush (f := ⟨e, he.continuous⟩) he x n).1 ?_⟩
    rw [hs x, ← pairPush_squeeze he c' hr hb' (hKε x hx)
      (mapsTo_squeeze_compl he c' hr hb' (hKε x hx)) (hA x)]
    exact congrArg _ (localHomologyRestriction_pairPush h3 hx _ w)
  exact ⟨o, fun x => (congrArg (fun z : LocalOrientation X x n =>
    pairPush ⟨e, he.continuous⟩ (mapsTo_compl_singleton he.injective x) n z.val) (ho x)).trans
      (hs x)⟩

/-- **The evaluation on the fundamental class of the interior** is the evaluation on the class
`w`. -/
theorem IsRestrictedOrientation.endFunctional_eq {n : ℕ} {w : PairHomology W A (n + 1)}
    (hn : finrank ℝ E = n + 1) {o : HomologicalOrientation X E (n + 1)}
    (ho : IsRestrictedOrientation he hA w o) (hb : c.boundary = A) {k : Type} [CommRing k]
    {F : Set X} (hF : IsCompact Fᶜ) (hFc : ∀ x ∉ F, c.size ≤ c.dist (e x))
    (h : MapsTo (c.squeeze he hr) A F) (a : PairH k X F (n + 1)) :
    endFunctional o hn hF a = pairEval w (pairPull (c.squeeze he hr) h (n + 1) a) := by
  have h1 : MapsTo (c.squeeze he hr) A Fᶜᶜ := (compl_compl F).symm ▸ h
  change pairEval (o.fundamentalClassOn hn hF) (res (compl_compl F).subset (n + 1) a) = _
  rw [← ho.pairPush_squeeze_eq he c hr hb hn hF (fun x hx => hFc x hx) h1, ← pairEval_pairPull,
    pairPull_res]

end Collar

section Twist

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
  {B : Set Y} {j n : ℕ}

/-- **The form of a map** `T` of the pair `(X, A)`: the bilinear form `(a, b) ↦ μ(a ⌣ T^*b)` on
`Hʲ(X, A; k)`. -/
def twistForm (T : C(X, X)) (hT : MapsTo T A A) (h : j + j = n) (μ : PairH k X A n →ₗ[k] k) :
    PairH k X A j →ₗ[k] PairH k X A j →ₗ[k] k :=
  ((pairCup A h).compl₂ (pairPull T hT j)).compr₂ μ

theorem twistForm_apply (T : C(X, X)) (hT : MapsTo T A A) (h : j + j = n)
    (μ : PairH k X A n →ₗ[k] k) (a b : PairH k X A j) :
    twistForm T hT h μ a b = μ (pairCup A h a (pairPull T hT j b)) := rfl

/-- **Invariance of the index**: an equivariant map that induces an isomorphism in the middle
degree preserves the index of the form. -/
theorem quadIndex_twistForm {T : C(X, X)} {hT : MapsTo T A A} {T' : C(Y, Y)} {hT' : MapsTo T' B B}
    {f : C(X, Y)} (hf : MapsTo f A B) (hfT : f.comp T = T'.comp f) (h : j + j = n)
    (hb : Function.Bijective (pairPull (k := ℝ) f hf j)) {μ : PairH ℝ X A n →ₗ[ℝ] ℝ}
    {μ' : PairH ℝ Y B n →ₗ[ℝ] ℝ} (hμ : ∀ a, μ' a = μ (pairPull f hf n a)) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (twistForm T' hT' h μ')) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap (twistForm T hT h μ)) := by
  refine quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ hb) fun a => ?_
  change μ (pairCup A h (pairPull f hf j a) (pairPull T hT j (pairPull f hf j a))) =
    μ' (pairCup B h a (pairPull T' hT' j a))
  rw [hμ, pairPull_pairCup f hf, pairPull_pairPull, pairPull_pairPull]
  exact congrArg (fun g => μ (pairCup A h (pairPull f hf j a) g))
    (LinearMap.congr_fun (pairPull_congr hfT _ _ j) a)

end Twist

section Index

variable {W S X : Type} [TopologicalSpace W] [TopologicalSpace S] [TopologicalSpace X]
  {A : Set W} {e : X → W} [CompactSpace W] [Nonempty X] {c : ClosedCollar W S}
  {he : IsOpenEmbedding e} {hr : range e = {x | 0 < c.dist x}}

omit [CompactSpace W] in
/-- An involution that preserves the collar commutes with the map that pushes the boundary into the
interior. -/
theorem squeeze_comp {T : C(W, W)} {T' : C(X, X)} {τ : S → S} (hd : ∀ x, c.dist (T x) = c.dist x)
    (hp : ∀ x, c.dist x < c.size → c.proj (T x) = τ (c.proj x)) (hTT : ∀ x, e (T' x) = T (e x)) :
    (c.squeeze he hr).comp T = T'.comp (c.squeeze he hr) := by
  refine ContinuousMap.ext fun x => he.injective ?_
  change e (c.squeeze he hr (T x)) = e (T' (c.squeeze he hr x))
  rw [hTT, c.apply_squeeze he hr, c.apply_squeeze he hr]
  have hs := c.size_pos
  rcases le_total (c.dist x) (c.size / 2) with h1 | h1
  · have h2 := c.pushIn_bounds 1 h1
    rw [c.pushIn_of_le 1 h1, c.pushIn_of_le 1 (by rwa [hd]), hd, hp x (by linarith)]
    have h3 := c.dist_param _ (c.proj x) h2.1 h2.2
    have h4 := c.proj_param _ (c.proj x) h2.1 h2.2
    have h5 := c.param_dist (T (c.param (max (c.dist x) ((1 : unitInterval) * (c.size / 2)),
      c.proj x))) (by rw [hd, h3]; exact h2.2)
    rw [hd, hp _ (by rw [h3]; exact h2.2), h3, h4] at h5
    exact h5
  · rw [c.pushIn_of_ge 1 h1, c.pushIn_of_ge 1 (by rwa [hd])]

variable [T1Space W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space X] [ChartedSpace E X] {hA : ∀ x, e x ∉ A} {j n : ℕ} {w : PairHomology W A (n + 1)}

/-- **The index of an involution on the interior.** Let the cut data `D` on the interior `X` of `W`
have the neighbourhood of infinity `{dist < ε}` and the involution that is the restriction of `T`.
The form `(x, y) ↦ ⟨x ⌣ T^*y, [X]⟩` on `Hʲ(X, fin; ℝ)` has the index of the form
`(a, b) ↦ ⟨a ⌣ T^*b, w⟩` on `Hʲ(W, A; ℝ)`. -/
theorem IsRestrictedOrientation.quadIndex_totalForm {o : HomologicalOrientation X E (n + 1)}
    (ho : IsRestrictedOrientation he hA w o) (hr : range e = {x | 0 < c.dist x})
    (hb : c.boundary = A) (hn : finrank ℝ E = n + 1) (h : j + j = n + 1) {T : C(W, W)}
    (hT : MapsTo T A A) {τ : S → S} (hd : ∀ x, c.dist (T x) = c.dist x)
    (hp : ∀ x, c.dist x < c.size → c.proj (T x) = τ (c.proj x)) (D : Cut X)
    (hF : IsCompact D.finᶜ) (hDT : ∀ x, e (D.T x) = T (e x))
    {ε : ℝ} (hε : 0 < ε) (hεc : ε ≤ c.size) (hD : ∀ x, x ∈ D.fin ↔ c.dist (e x) < ε) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (D.totalForm h (endFunctional o hn hF))) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap (twistForm T hT h (pairEval (k := ℝ) w))) := by
  let c' := c.shrink hε hεc
  have hs : (c'.interior he hr).collarSet = D.fin := Set.ext fun x => (hD x).symm
  have hm : MapsTo (c'.squeeze he hr) A D.fin := by
    have h1 := c'.mapsTo_squeeze he hr
    rw [hs] at h1
    exact hb ▸ h1
  have hbij : Function.Bijective (pairPull (k := ℝ) (c'.squeeze he hr) hm j) := by
    subst hb
    have h1 := c'.bijective_pairPull_squeeze (k := ℝ) he hr j
    revert h1
    generalize_proofs h2 h3
    revert h3
    rw [hs]
    exact fun _ h => h
  refine quadIndex_twistForm (T' := D.T) (hT' := D.mapsTo_fin) hm
    (squeeze_comp (c := c') hd (fun x hx => hp x (hx.trans_le hεc)) hDT) h hbij fun a => ?_
  exact ho.endFunctional_eq he c' hr hn hb hF (fun x hx => not_lt.1 fun h1 => hx ((hD x).2 h1)) hm a

omit [T1Space W] [T2Space X] in
/-- **Finite dimension** of the cohomology of the interior relative to a neighbourhood of
infinity. -/
theorem finiteDimensional_pairH_interior {k : Type} [Field k] (hr : range e = {x | 0 < c.dist x})
    (he : IsOpenEmbedding e) (hb : c.boundary = A) {F : Set X} {ε : ℝ} (hε : 0 < ε)
    (hεc : ε ≤ c.size) (hF : ∀ x, x ∈ F ↔ c.dist (e x) < ε) (j : ℕ)
    [FiniteDimensional k (PairH k W A j)] : FiniteDimensional k (PairH k X F j) := by
  let c' := c.shrink hε hεc
  obtain rfl : (c'.interior he hr).collarSet = F := Set.ext fun x => (hF x).symm
  subst hb
  have : FiniteDimensional k (PairH k W c'.boundary j) :=
    ‹FiniteDimensional k (PairH k W c.boundary j)›
  exact (LinearEquiv.ofBijective _
    (c'.bijective_pairPull_squeeze (k := k) he hr j)).symm.finiteDimensional

end Index

end TopComb.NormalFieldCuts
