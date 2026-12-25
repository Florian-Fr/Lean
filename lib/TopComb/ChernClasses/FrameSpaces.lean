module

public import TopComb.SerreGeneralGroups.BorelLerayHirsch
public import TopComb.CompactClassifyingFiltration.SimplexDecomposition

/-!
# The Leray–Hirsch theorem for bundles with frames

Let `p : S → X` be a continuous map with local sections, together with a space `G` and a map
`G × S → S` over `X` which identifies `G` with every fibre of `S`, by the choice of a point `s` of
the fibre, continuously in `s` (`TopComb.FrameSpace`). An example is the space of the frames of the
fibres of a vector bundle, where `G` is the general linear group. Let `(T, T')` be a pair over `X`
with a map `S × R → T` over `X`, for a pair `(R, R')`, which identifies `(R, R')` with the fibre of
`(T, T')`, for every point `s` of `S`, continuously in `s` (`TopComb.FrameSpace.PairOver`).

If `G` is path connected, classes `c q i ∈ H^q(T, T'; k)`, finitely many in every degree, that
restrict to a basis of the cohomology of the fibre `(R, R')` over some point of every path component
of `X` give bijective Leray–Hirsch maps
(`TopComb.FrameSpace.PairOver.bijective_pairLerayHirsch`). The space `X` and the commutative ring
`k` are arbitrary.

The proof uses the Leray–Hirsch theorem for a pair with a chart system
(`TopComb.ChartSystem.bijective_pairLerayHirsch`). Every singular simplex of `X` lifts to `S`, and a
lift `e` gives the chart `(t, y) ↦ e(t) · y`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology Set Module Bundle

namespace TopComb

/-- The map of pairs given by a map of the ambient spaces that preserves the subspaces. -/
def pairHom {P Q : TopPair.{0}} (f : C(P.fst, Q.fst)) (h : ∀ a, f (P.map a) ∈ range Q.map) :
    P ⟶ Q :=
  TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom ⟨fun a ↦ (h a).choose, by
      refine Q.prop.continuous_iff.2 ?_
      have hc : Continuous fun a ↦ f (P.map a) := by fun_prop
      exact hc.congr fun a ↦ (h a).choose_spec.symm⟩)
    (TopCat.ext fun a ↦ (h a).choose_spec)

theorem pairHom_apply {P Q : TopPair.{0}} (f : C(P.fst, Q.fst))
    (h : ∀ a, f (P.map a) ∈ range Q.map) (x : P.fst) : TopPair.Hom.fst (pairHom f h) x = f x := rfl

/-- **The singular simplices and the path components.** Let `c : Z → J` be constant on the path
components and `i j : A j → Z` embeddings with the images `c⁻¹(j)`. Every singular simplex of `Z`
comes from exactly one singular simplex of exactly one of the spaces `A j`. -/
theorem isSimplexDecomposition_of_embeddings {J Z : Type} [TopologicalSpace Z] {A : J → Type}
    [∀ j, TopologicalSpace (A j)] (i : ∀ j, C(A j, Z)) (c : Z → J)
    (hi : ∀ j, IsEmbedding (i j)) (hc : ∀ x y, Joined x y → c x = c y)
    (hr : ∀ j x, x ∈ range (i j) ↔ c x = j) : IsSimplexDecomposition fun j ↦
      TopCat.toSSet.map (X := TopCat.of (A j)) (Y := TopCat.of Z) (TopCat.ofHom (i j)) := by
  intro n
  constructor
  · rintro ⟨j, x⟩ ⟨j', x'⟩ h
    have h₁ (t : TopSimplex n) : i j (singularSimplex x t) = i j' (singularSimplex x' t) :=
      DFunLike.congr_fun (congrArg singularSimplex h) t
    obtain rfl : j = j' := by
      rw [← (hr j _).1 ⟨singularSimplex x default, rfl⟩, h₁]
      exact (hr j' _).1 ⟨_, rfl⟩
    exact congrArg (Sigma.mk j) (singularSimplex.injective (ContinuousMap.ext fun t ↦
      (hi j).injective (h₁ t)))
  · intro ρ
    have h (t : TopSimplex n) :
        singularSimplex ρ t ∈ range (i (c (singularSimplex ρ default))) :=
      (hr _ _).2 (hc _ _ ((PathConnectedSpace.joined t default).map (singularSimplex ρ).continuous))
    choose w hw using h
    have hw' : Continuous w := (hi _).continuous_iff.2
      ((singularSimplex ρ).continuous.congr fun t ↦ (hw t).symm)
    exact ⟨⟨c (singularSimplex ρ default), singularSimplex.symm ⟨w, hw'⟩⟩,
      singularSimplex.injective (ContinuousMap.ext hw)⟩

/-- A space `S` over `X` with local sections and a map `G × S → S` over `X` that identifies `G` with
every fibre, continuously in the base point `s`. -/
structure FrameSpace (G S X : Type) [TopologicalSpace G] [TopologicalSpace S]
    [TopologicalSpace X] where
  /-- The projection. -/
  proj : C(S, X)
  /-- The operation. -/
  smul : C(G × S, S)
  proj_smul : ∀ g s, proj (smul (g, s)) = proj s
  /-- The element `g` with `g · s = s'`, for two points `s`, `s'` of a fibre. -/
  div : C({z : S × S // proj z.1 = proj z.2}, G)
  smul_div : ∀ z, smul (div z, z.1.1) = z.1.2
  div_smul : ∀ g s, div ⟨(s, smul (g, s)), (proj_smul g s).symm⟩ = g
  exists_section : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ s : C(U, S), ∀ u, proj (s u) = u

namespace FrameSpace

variable {G S X X' : Type} [TopologicalSpace G] [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace X'] (Φ : FrameSpace G S X)

/-! ### Pullback and lifts -/

/-- The pullback along a map. -/
def pullback (f : C(X', X)) : FrameSpace G {z : X' × S // f z.1 = Φ.proj z.2} X' where
  proj := ⟨fun z ↦ z.1.1, by fun_prop⟩
  smul := ⟨fun z ↦ ⟨(z.2.1.1, Φ.smul (z.1, z.2.1.2)), z.2.2.trans (Φ.proj_smul _ _).symm⟩, by
    fun_prop⟩
  proj_smul _ _ := rfl
  div := ⟨fun z ↦ Φ.div ⟨(z.1.1.1.2, z.1.2.1.2),
    z.1.1.2.symm.trans ((congrArg f z.2).trans z.1.2.2)⟩, by fun_prop⟩
  smul_div z := Subtype.ext (Prod.ext z.2 (Φ.smul_div _))
  div_smul g s := Φ.div_smul g s.1.2
  exists_section x := by
    obtain ⟨U, hU, hx, s, hs⟩ := Φ.exists_section (f x)
    exact ⟨f ⁻¹' U, hU.preimage f.continuous, hx, ⟨fun u ↦ ⟨(u.1, s ⟨f u.1, u.2⟩),
      (hs ⟨f u.1, u.2⟩).symm⟩, by fun_prop⟩, fun _ ↦ rfl⟩

/-- The trivialization given by a local section. -/
def trivialization {U : Set X} (hU : IsOpen U) (s : C(U, S)) (hs : ∀ u, Φ.proj (s u) = u) :
    Trivialization G Φ.proj := by
  classical
  exact
  { toFun z := (Φ.proj z, if h : Φ.proj z ∈ U then Φ.div ⟨(s ⟨_, h⟩, z), hs _⟩ else
      Φ.div ⟨(z, z), rfl⟩)
    invFun z := if h : z.1 ∈ U then Φ.smul (z.2, s ⟨z.1, h⟩) else
      (Φ.exists_section z.1).choose_spec.2.2.choose ⟨z.1, (Φ.exists_section z.1).choose_spec.2.1⟩
    source := Φ.proj ⁻¹' U
    target := U ×ˢ univ
    baseSet := U
    map_source' _ hz := ⟨hz, trivial⟩
    map_target' z hz := by
      rw [mem_preimage, dite_eq_left hz.1]
      exact (congrArg (· ∈ U) ((Φ.proj_smul z.2 _).trans (hs ⟨z.1, hz.1⟩))).mpr hz.1
    left_inv' z hz := by
      have hz' : Φ.proj z ∈ U := hz
      simp only [dite_eq_left hz']
      exact Φ.smul_div ⟨(s ⟨_, hz'⟩, z), hs _⟩
    right_inv' z hz := by
      have h₁ : Φ.proj (Φ.smul (z.2, s ⟨z.1, hz.1⟩)) = z.1 := (Φ.proj_smul _ _).trans (hs _)
      have h₂ : Φ.proj (Φ.smul (z.2, s ⟨z.1, hz.1⟩)) ∈ U :=
        (congrArg (· ∈ U) h₁).mpr hz.1
      simp only [dite_eq_left hz.1, dite_eq_left h₂]
      have h₃ : s ⟨_, h₂⟩ = s ⟨z.1, hz.1⟩ := congrArg s (Subtype.ext h₁)
      have h₄ : (⟨(s ⟨_, h₂⟩, Φ.smul (z.2, s ⟨z.1, hz.1⟩)), hs _⟩ :
          {z : S × S // Φ.proj z.1 = Φ.proj z.2}) =
            ⟨(s ⟨z.1, hz.1⟩, Φ.smul (z.2, s ⟨z.1, hz.1⟩)), (Φ.proj_smul _ _).symm⟩ :=
        Subtype.ext (Prod.ext h₃ rfl)
      exact Prod.ext h₁ ((congrArg Φ.div h₄).trans (Φ.div_smul z.2 (s ⟨z.1, hz.1⟩)))
    open_source := hU.preimage Φ.proj.continuous
    open_target := hU.prod isOpen_univ
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun _ _ := rfl
    continuousOn_toFun := by
      refine Φ.proj.continuous.continuousOn.prodMk ?_
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun z : Φ.proj ⁻¹' U ↦ Φ.div ⟨(s ⟨_, z.2⟩, z.1), hs _⟩ := by fun_prop
      refine hc.congr fun z ↦ ?_
      rw [Set.domRestrict_apply, dite_eq_left (show Φ.proj z.1 ∈ U from z.2)]
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun z : (U ×ˢ univ : Set (X × G)) ↦
          Φ.smul (z.1.2, s ⟨z.1.1, z.2.1⟩) := by fun_prop
      refine hc.congr fun z ↦ ?_
      rw [Set.domRestrict_apply, dite_eq_left z.2.1] }

theorem baseSet_trivialization {U : Set X} (hU : IsOpen U) (s : C(U, S))
    (hs : ∀ u, Φ.proj (s u) = u) : (Φ.trivialization hU s hs).baseSet = U := rfl

/-- **Lifts.** Every map of a contractible compact Hausdorff space to `X` lifts to `S`. -/
theorem exists_lift {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [ContractibleSpace K] (σ : C(K, X)) : ∃ e : C(K, S), ∀ t, Φ.proj (e t) = σ t := by
  have h := hasHomotopyLiftingProperty_of_exists_trivialization (p := (Φ.pullback σ).proj)
    (fun t ↦ by
      obtain ⟨U, hU, ht, s, hs⟩ := (Φ.pullback σ).exists_section t
      exact ⟨(Φ.pullback σ).trivialization hU s hs,
        ((Φ.pullback σ).baseSet_trivialization hU s hs).symm ▸ ht⟩) K
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic K).1 inferInstance
  obtain ⟨U, hU, hv, s, hs⟩ := (Φ.pullback σ).exists_section v
  obtain ⟨L, hL, -⟩ := h (.const K (s ⟨v, hv⟩)) H.symm.toContinuousMap fun a ↦
    (H.symm.map_zero_left a).trans (hs ⟨v, hv⟩).symm
  refine ⟨⟨fun a ↦ (L (1, a)).1.2, by fun_prop⟩, fun a ↦ (L (1, a)).2.symm.trans ?_⟩
  exact congrArg σ ((congrFun hL (1, a)).trans (H.symm.map_one_left a))

/-- Two lifts of the same map differ by a map to `G`. -/
theorem exists_smul_eq {K : Type} [TopologicalSpace K] (e e' : C(K, S))
    (h : ∀ t, Φ.proj (e t) = Φ.proj (e' t)) :
    ∃ γ : C(K, G), ∀ t, Φ.smul (γ t, e t) = e' t :=
  ⟨⟨fun t ↦ Φ.div ⟨(e t, e' t), h t⟩, by fun_prop⟩, fun t ↦ Φ.smul_div ⟨(e t, e' t), h t⟩⟩

include Φ in
/-- If `X` and `G` are path connected, any two points of `S` are joined by a path. -/
theorem joined [PathConnectedSpace X] [PathConnectedSpace G] (a b : S) : Joined a b := by
  have : ContractibleSpace unitInterval := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  let δ : Path (Φ.proj a) (Φ.proj b) := (PathConnectedSpace.joined _ _).somePath
  obtain ⟨e, he⟩ := Φ.exists_lift (K := unitInterval) δ.toContinuousMap
  have h₀ : Φ.proj (e 0) = Φ.proj a := (he 0).trans δ.source
  have h₁ : Φ.proj (e 1) = Φ.proj b := (he 1).trans δ.target
  let γ : Path (Φ.div ⟨(e 0, a), h₀⟩) (Φ.div ⟨(e 1, b), h₁⟩) :=
    (PathConnectedSpace.joined _ _).somePath
  refine ⟨⟨⟨fun t ↦ Φ.smul (γ t, e t), by fun_prop⟩, ?_, ?_⟩⟩
  · exact (congrArg (fun g ↦ Φ.smul (g, e 0)) γ.source).trans (Φ.smul_div ⟨(e 0, a), h₀⟩)
  · exact (congrArg (fun g ↦ Φ.smul (g, e 1)) γ.target).trans (Φ.smul_div ⟨(e 1, b), h₁⟩)

/-! ### Pairs over the base -/

/-- A pair `(T, T')` over `X` that is identified with the pair `(R, R')` on the fibre by every point
of `S`. -/
structure PairOver (R T : TopPair.{0}) (q : T.fst ⟶ TopCat.of X) where
  /-- The maps of the fibre given by the elements of `G`. -/
  act : G → (R ⟶ R)
  /-- The map `(s, y) ↦ s · y`. -/
  map : C(S × R.fst, T.fst)
  proj_map : ∀ s y, q (map (s, y)) = Φ.proj s
  map_smul : ∀ g s y, map (Φ.smul (g, s), y) = map (s, TopPair.Hom.fst (act g) y)
  mem_iff : ∀ s y, map (s, y) ∈ range T.map ↔ y ∈ range R.map
  /-- The point `y` with `s · y = z`. -/
  coord : C({z : S × T.fst // Φ.proj z.1 = q z.2}, R.fst)
  map_coord : ∀ z, map (z.1.1, coord z) = z.1.2
  coord_map : ∀ s y, coord ⟨(s, map (s, y)), (proj_map s y).symm⟩ = y

namespace PairOver

variable {Φ} {R T : TopPair.{0}} {q : T.fst ⟶ TopCat.of X} (Ψ : Φ.PairOver R T q)

theorem map_injective {s : S} {y y' : R.fst} (h : Ψ.map (s, y) = Ψ.map (s, y')) : y = y' := by
  rw [← Ψ.coord_map s y, ← Ψ.coord_map s y']
  exact congrArg Ψ.coord (Subtype.ext (Prod.ext rfl h))

/-- The map of pairs `y ↦ s · y`, an identification with the fibre over the point below `s`. -/
def fibre (s : S) : R ⟶ T :=
  pairHom ⟨fun y ↦ Ψ.map (s, y), by fun_prop⟩ fun a ↦ (Ψ.mem_iff s (R.map a)).2 ⟨a, rfl⟩

theorem fibre_apply (s : S) (y : R.fst) : TopPair.Hom.fst (Ψ.fibre s) y = Ψ.map (s, y) := rfl

/-- The map of singular simplices `S → X`. -/
abbrev singularProj (Φ : FrameSpace G S X) :
    TopCat.toSSet.obj (TopCat.of S) ⟶ TopCat.toSSet.obj (TopCat.of X) :=
  TopCat.toSSet.map (TopCat.ofHom Φ.proj)

/-- The map `(t, y) ↦ e(t) · y`. -/
def chartMap {p : ℕ} (e : C(TopSimplex p, S)) : C(TopSimplex p × R.fst, T.fst) :=
  ⟨fun z ↦ Ψ.map (e z.1, z.2), by fun_prop⟩

theorem chartMap_apply {p : ℕ} (e : C(TopSimplex p, S)) (t : TopSimplex p) (y : R.fst) :
    Ψ.chartMap e (t, y) = Ψ.map (e t, y) := rfl

/-- **The chart** `(t, y) ↦ e(t) · y` over a singular simplex. -/
def chart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋p⦌) :
    SimplexChart (TopPair.toSSetPair.obj R) (P := TopPair.toSSetPair.obj T) (TopCat.toSSet.map q)
      ((singularProj Φ).app _ e) :=
  singularChart q (Ψ.chartMap (singularSimplex e)) (fun _ _ ↦ Ψ.proj_map _ _)
    fun _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩

theorem isPullback_chart {p : ℕ} (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋p⦌) :
    (Ψ.chart e).IsPullback where
  mem_iff n z hz := mem_pairSub_toSSetPair.2 fun t ↦
    (Ψ.mem_iff (singularSimplex e (affineMap z.1 t)) _).1 (mem_pairSub_toSSetPair.1 hz t)
  injective n α f f' h := singularSimplex.injective (ContinuousMap.ext fun t ↦
    Ψ.map_injective (s := singularSimplex e (affineMap α t))
      (DFunLike.congr_fun (congrArg singularSimplex h) t))
  surjective n α ρ h := by
    have h' (t : TopSimplex n) : Φ.proj (singularSimplex e (affineMap α t)) =
        q (singularSimplex ρ t) := (DFunLike.congr_fun (congrArg singularSimplex h) t).symm
    refine ⟨singularSimplex.symm ⟨fun t ↦ Ψ.coord ⟨(singularSimplex e (affineMap α t),
      singularSimplex ρ t), h' t⟩, Ψ.coord.continuous.comp (by fun_prop)⟩,
      singularSimplex.injective (ContinuousMap.ext fun t ↦
        Ψ.map_coord ⟨(singularSimplex e (affineMap α t), singularSimplex ρ t), h' t⟩)⟩

variable {k : Type} [CommRing k]

/-- **Change of the lift.** The classes for two lifts of a simplex of `X` differ by the operation
of an element of `G`. -/
theorem exists_valueClass_chart_eq {p : ℕ} (e e' : (TopCat.toSSet.obj (TopCat.of S)) _⦋p⦌)
    (h : (singularProj Φ).app _ e = (singularProj Φ).app _ e') :
    ∃ g : G, ∀ {m n : ℕ} (hn : p + m = n) (x : filteredCochains (P := TopPair.toSSetPair.obj T) k
      (TopCat.toSSet.map q) 1 p n), (Ψ.chart e').valueClass hn x =
        relPullback k (TopPair.toSSetPair.map (Ψ.act g)) m ((Ψ.chart e).valueClass hn x) := by
  have h' (t : TopSimplex p) : Φ.proj (singularSimplex e t) = Φ.proj (singularSimplex e' t) :=
    DFunLike.congr_fun (congrArg singularSimplex h) t
  obtain ⟨γ, hγ⟩ := Φ.exists_smul_eq (singularSimplex e) (singularSimplex e') h'
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic (TopSimplex p)).1 inferInstance
  refine ⟨γ v, fun {m n} hn x ↦ ?_⟩
  let H₁ : C(TopSimplex p × R.fst, T.fst) :=
    ⟨fun z ↦ Ψ.map (Φ.smul (γ v, singularSimplex e z.1), z.2), by fun_prop⟩
  have hH₁ (s y) : q (H₁ (s, y)) = singularSimplex ((singularProj Φ).app _ e) s :=
    (Ψ.proj_map _ _).trans (Φ.proj_smul _ _)
  have h₁ := valueClass_singularChart_comp (S := T) (g := q) (Ψ.act (γ v))
    (H := Ψ.chartMap (singularSimplex e)) (σ := (singularProj Φ).app _ e)
    (fun _ _ ↦ Ψ.proj_map _ _) (fun _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩) (H' := H₁) hH₁
    (fun _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩) (fun s y ↦ Ψ.map_smul _ _ _) hn x
  refine Eq.trans ?_ h₁
  let K : C(TopSimplex p × (unitInterval × R.fst), T.fst) :=
    ⟨fun z ↦ Ψ.map (Φ.smul (γ (H (z.2.1, z.1)), singularSimplex e z.1), z.2.2), by fun_prop⟩
  have hK₀ (s : TopSimplex p) (y : R.fst) : K (s, 0, y) = Ψ.chartMap (singularSimplex e') (s, y) :=
    congrArg (fun a ↦ Ψ.map (a, y)) ((congrArg (fun t ↦ Φ.smul (γ t, singularSimplex e s))
      (H.apply_zero s)).trans (hγ s))
  have hK₁ (s : TopSimplex p) (y : R.fst) : K (s, 1, y) = H₁ (s, y) :=
    congrArg (fun t ↦ Ψ.map (Φ.smul (γ t, singularSimplex e s), y)) (H.apply_one s)
  have h₄ := valueClass_singularChart_eq_of_homotopy (S := T) (g := q) (R := R)
    (H₀ := Ψ.chartMap (singularSimplex e')) (σ := (singularProj Φ).app _ e) (H₁ := H₁)
    (fun s _ ↦ (Ψ.proj_map _ _).trans (h' s).symm) (fun _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩) hH₁
    (fun _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩) K
    (fun _ _ ↦ (Ψ.proj_map _ _).trans (Φ.proj_smul _ _))
    (fun _ _ a ↦ (Ψ.mem_iff _ _).2 ⟨a, rfl⟩) hK₀ hK₁ hn x
  exact (SimplexChart.valueClass_congr rfl hn x).trans h₄

/-- The constant simplex of dimension zero at a point of `S`. -/
def pointSimplex (s : S) : (TopCat.toSSet.obj (TopCat.of S)) _⦋0⦌ :=
  singularSimplex.symm (.const _ s)

theorem exists_eq_pointSimplex (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋0⦌) :
    ∃ s, e = pointSimplex s :=
  ⟨singularSimplex e default, singularSimplex.injective (ContinuousMap.ext fun t ↦
    congrArg (singularSimplex e) (Subsingleton.elim t default))⟩

variable (k) in
/-- **The chart system** of a pair over a path connected space. -/
def chartSystem [PathConnectedSpace X] [PathConnectedSpace G] :
    ChartSystem (P := TopPair.toSSetPair.obj T) k (TopCat.toSSet.map q)
      fun g ↦ TopPair.toSSetPair.map (Ψ.act g) where
  total := TopCat.toSSet.obj (TopCat.of S)
  proj := singularProj Φ
  surjective {p} σ := by
    obtain ⟨e, he⟩ := Φ.exists_lift (singularSimplex σ)
    exact ⟨singularSimplex.symm e, singularSimplex.injective (ContinuousMap.ext he)⟩
  chart := Ψ.chart
  isPullback := Ψ.isPullback_chart
  chart_map f e := by
    ext n z
    refine (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun t ↦ ?_)
    have h := StdSimplex.map_map t (show n.unop ⟶ ⦋_⦌ from stdSimplex.objEquiv z.1) f
    exact congrArg (fun s ↦ Ψ.map (singularSimplex e s, TopCat.toSSetObjEquiv R.fst n z.2 t)) h
  change e e' h := Ψ.exists_valueClass_chart_eq e e' h
  translate g e := by
    obtain ⟨s, rfl⟩ := exists_eq_pointSimplex e
    exact ⟨pointSimplex (Φ.smul (g, s)), fun n f ↦ singularSimplex.injective (ContinuousMap.ext
      fun t ↦ Ψ.map_smul g s _)⟩
  edge a b := by
    obtain ⟨x, rfl⟩ := exists_eq_pointSimplex a
    obtain ⟨y, rfl⟩ := exists_eq_pointSimplex b
    let δ : Path x y := (joined Φ x y).somePath
    have h₁ (j : Fin 2) (t : TopSimplex 0) :
        (StdSimplex.map j.succAbove t : TopSimplex 1) = StdSimplex.single (j.succAbove 0) := by
      rw [Subsingleton.elim t (StdSimplex.single 0), StdSimplex.map_single]
    refine ⟨singularSimplex.symm (δ.toContinuousMap.comp
      ⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩), ?_, ?_⟩
    · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
      refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 0 t)).trans ?_
      exact (congrArg δ StdSimplex.homeomorphI_single_one).trans δ.target
    · refine singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_)
      refine (congrArg (fun s ↦ δ (StdSimplex.homeomorphI s)) (h₁ 1 t)).trans ?_
      exact (congrArg δ StdSimplex.homeomorphI_single_zero).trans δ.source

/-- The Leray–Hirsch theorem over a path connected space. -/
theorem bijective_pairLerayHirsch_of_pathConnected [PathConnectedSpace X] [PathConnectedSpace G]
    {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p) (s : S)
    (hc : ∀ p, LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (Ψ.fibre s) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopPair.singularCohomologyMap (Ψ.fibre s) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) T q c m) :=
  (Ψ.chartSystem k).bijective_pairLerayHirsch (e₀ := pointSimplex s)
    (j := TopPair.toSSetPair.map (Ψ.fibre s)) (fun _ _ ↦ singularSimplex.injective
      (ContinuousMap.ext fun _ ↦ rfl)) (fun p ↦ Basis.mk (hc p).1 (hc p).2) c
    (fun p i ↦ Basis.mk_apply (hc p).1 (hc p).2 i) m

/-! ### Pullbacks and arbitrary bases -/

/-- The pullback of a pair over `X` along a map. -/
def _root_.TopComb.pullbackPair (q : T.fst ⟶ TopCat.of X) (f : C(X', X)) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of {z : X' × T.fst // f z.1 = q z.2}) {z | z.1.2 ∈ range T.map}

/-- The projection of the pullback of a pair. -/
def _root_.TopComb.pullbackPairProj (q : T.fst ⟶ TopCat.of X) (f : C(X', X)) :
    (pullbackPair q f).fst ⟶ TopCat.of X' :=
  TopCat.ofHom (⟨fun z ↦ z.1.1, by fun_prop⟩ : C({z : X' × T.fst // f z.1 = q z.2}, X'))

/-- The map of the pullback of a pair to the pair. -/
def _root_.TopComb.pullbackPairMap (q : T.fst ⟶ TopCat.of X) (f : C(X', X)) :
    pullbackPair q f ⟶ T :=
  pairHom (P := pullbackPair q f)
    (⟨fun z ↦ z.1.2, by fun_prop⟩ : C({z : X' × T.fst // f z.1 = q z.2}, T.fst)) fun a ↦ a.2

theorem mem_range_pullbackPair (f : C(X', X)) (z : {z : X' × T.fst // f z.1 = q z.2}) :
    z ∈ range (pullbackPair q f).map ↔ z.1.2 ∈ range T.map :=
  ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨z, h⟩, rfl⟩⟩

/-- The pullback along a map. -/
def pullback (f : C(X', X)) :
    (Φ.pullback f).PairOver R (pullbackPair q f) (pullbackPairProj q f) where
  act := Ψ.act
  map := (⟨fun z ↦ ⟨(z.1.1.1, Ψ.map (z.1.1.2, z.2)), z.1.2.trans (Ψ.proj_map _ _).symm⟩, by
    fun_prop⟩ : C({z : X' × S // f z.1 = Φ.proj z.2} × R.fst, {z : X' × T.fst // f z.1 = q z.2}))
  proj_map _ _ := rfl
  map_smul g s y := Subtype.ext (Prod.ext rfl (Ψ.map_smul g s.1.2 y))
  mem_iff s y := (mem_range_pullbackPair f _).trans (Ψ.mem_iff s.1.2 y)
  coord := ⟨fun z ↦ Ψ.coord ⟨(z.1.1.1.2, z.1.2.1.2),
    z.1.1.2.symm.trans ((congrArg f z.2).trans z.1.2.2)⟩, Ψ.coord.continuous.comp (by fun_prop)⟩
  map_coord z := Subtype.ext (Prod.ext z.2 (Ψ.map_coord ⟨(z.1.1.1.2, z.1.2.1.2),
    z.1.1.2.symm.trans ((congrArg f z.2).trans z.1.2.2)⟩))
  coord_map s y := Ψ.coord_map s.1.2 y

/-- **The Leray–Hirsch theorem for bundles with frames.** Let `(T, T')` be a pair over `X` that is
identified with `(R, R')` on the fibres by the points of a frame space `S` with path connected
group `G`. Let `c p i ∈ Hᵖ(T, T'; k)` be finitely many classes in every degree, and suppose that for
a set of points `s` of `S`, which lie over all path components of `X`, the restrictions of the
classes along `y ↦ s · y` form a basis of `H*(R, R'; k)`. Then the Leray–Hirsch maps
`(a_{p,i}) ↦ ∑ q^* a_{p,i} ⌣ c p i` are bijective. The space `X` is arbitrary. -/
theorem bijective_pairLerayHirsch [PathConnectedSpace G] {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : ∀ x, ∃ s, Joined (Φ.proj s) x ∧ ∀ p,
      LinearIndependent k (fun i ↦ TopPair.singularCohomologyMap (Ψ.fibre s) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (Set.range fun i ↦
          TopPair.singularCohomologyMap (Ψ.fibre s) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) T q c m) := by
  let κ : X → ZerothHomotopy X := Quotient.mk _
  have hκ (x y : X) (h : Joined x y) : κ x = κ y := Quotient.sound h
  let f (j : ZerothHomotopy X) : C({x // κ x = j}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine bijective_pairLerayHirsch_of_decomposition q (fun j ↦ pullbackPairProj q (f j))
    (fun j ↦ pullbackPairMap q (f j)) (fun j ↦ TopCat.ofHom (f j))
    (fun j ↦ TopCat.ext fun z ↦ z.2.symm) ?_ ?_
    (fun j z hz ↦ (mem_range_pullbackPair (f j) z).2 hz) c m fun j ↦ ?_
  · exact isSimplexDecomposition_of_embeddings f κ (fun j ↦ IsEmbedding.subtypeVal) hκ
      fun j x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
  · refine isSimplexDecomposition_of_embeddings (Z := T.fst)
      (A := fun j ↦ {z : {x // κ x = j} × T.fst // f j z.1 = q z.2})
      (fun j ↦ ⟨fun z ↦ z.1.2, by fun_prop⟩) (fun z ↦ κ (q z)) (fun j ↦ ?_)
      (fun x y h ↦ hκ _ _ (h.map q.hom.continuous)) fun j x ↦
        ⟨fun ⟨y, hy⟩ ↦ (congrArg (fun z ↦ κ (q z)) hy).symm.trans
          ((congrArg κ y.2).symm.trans y.1.1.2), fun h ↦ ⟨⟨(⟨q x, h⟩, x), rfl⟩, rfl⟩⟩
    refine .of_comp (by fun_prop) (g := fun x ↦ (q x, x)) (by fun_prop) ?_
    have h₁ : (fun x ↦ (q x, x)) ∘ (fun z : {z : {x // κ x = j} × T.fst // f j z.1 = q z.2} ↦
        z.1.2) = Prod.map Subtype.val id ∘ Subtype.val := funext fun z ↦ Prod.ext z.2.symm rfl
    exact h₁ ▸ (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal
  · obtain ⟨x, hx⟩ := Quotient.exists_rep j
    obtain ⟨s, hs, hs'⟩ := hc x
    have hsj : κ (Φ.proj s) = j := (hκ _ _ hs).trans hx
    have : PathConnectedSpace {x // κ x = j} := by
      refine ⟨⟨⟨x, hx⟩⟩, fun a b ↦ ?_⟩
      obtain ⟨γ⟩ : Joined a.1 b.1 := Quotient.exact (a.2.trans b.2.symm)
      have hγ (t : unitInterval) : κ (γ t) = j := by
        refine (hκ _ _ ?_).trans a.2
        have : PathConnectedSpace unitInterval :=
          isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
        have h₁ := (PathConnectedSpace.joined t 0).map γ.continuous
        rwa [γ.source] at h₁
      exact ⟨⟨⟨fun t ↦ ⟨γ t, hγ t⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩⟩
    refine (Ψ.pullback (f j)).bijective_pairLerayHirsch_of_pathConnected _
      ⟨(⟨Φ.proj s, hsj⟩, s), rfl⟩ (fun p ↦ ?_) m
    have h₁ (i : ι p) : TopPair.singularCohomologyMap ((Ψ.pullback (f j)).fibre
        ⟨(⟨Φ.proj s, hsj⟩, s), rfl⟩) p (TopPair.singularCohomologyMap (pullbackPairMap q (f j)) p
          (c p i)) = TopPair.singularCohomologyMap (Ψ.fibre s) p (c p i) := by
      have h₂ : (Ψ.pullback (f j)).fibre ⟨(⟨Φ.proj s, hsj⟩, s), rfl⟩ ≫ pullbackPairMap q (f j) =
          Ψ.fibre s := TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
      rw [← h₂, TopPair.singularCohomologyMap_comp]
      rfl
    simp only [h₁]
    exact hs' p

end PairOver

end FrameSpace

end TopComb
