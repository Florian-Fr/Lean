module

public import TopComb.CompactClassifyingFiltration.BorelBaseCharts
public import TopComb.CompactClassifyingFiltration.SimplexDecomposition
public import TopComb.SerreGeneralGroups.BorelLerayHirsch

/-!
# The Leray–Hirsch theorem over a Borel construction

Let `G` be a topological group, `F` and `X` two `G`-spaces, `A ⊆ F` an invariant subset and `k` a
commutative ring. The projection `(F × X)_G → X_G` has the pair `(F, A)` as fibre. If classes of
`H*_G(F × X, A × X; k)`, finitely many in every degree, restrict to a basis of `H*(F, A; k)` on
the fibres, then `(a_i) ↦ ∑ pr^* a_i ⌣ c_i` is bijective
(`TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom`). It suffices to consider one fibre over
every orbit of path components of `X`. No homology groups are used and `k` need not be a principal
ideal domain.

The space `X_G` is treated in two steps. If the translates of one path component cover `X`, the
charts of `TopComb.JoinBorel.baseChartSystem` give the result. In general every singular simplex of
`X_G` comes from exactly one orbit of path components
(`TopComb.JoinBorel.isSimplexDecomposition_induced`).

References: T. tom Dieck, *Transformation Groups*, III.(1.14) and Exercise III.(1.19), 1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial SSet TauCeti HomologicalComplex Topology MulAction
  Module

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F X : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-! ### Decompositions of a space -/

/-- **Decomposition of the singular simplices of a Borel construction.** Let `c : X → J` be an
invariant function that is constant on the path components, and let `i j : W j → X` be equivariant
embeddings with the images `c⁻¹(j)`. Every singular simplex of `X_G` comes from exactly one singular
simplex of exactly one of the spaces `(W j)_G`. -/
theorem isSimplexDecomposition_induced {J : Type} {W : J → Type} [∀ j, TopologicalSpace (W j)]
    [∀ j, MulAction G (W j)] (i : ∀ j, EquivariantMap G (W j) X) (c : X → J)
    (hi : ∀ j, IsEmbedding (i j)) (hc : ∀ (g : G) x, c (g • x) = c x)
    (hc' : ∀ x y, Joined x y → c x = c y) (hr : ∀ j x, x ∈ Set.range (i j) ↔ c x = j) :
    IsSimplexDecomposition fun j ↦ TopCat.toSSet.map (X := TopCat.of (Space G (W j)))
      (Y := TopCat.of (Space G X)) (TopCat.ofHom (induced (i j))) := by
  intro n
  constructor
  · rintro ⟨j, x⟩ ⟨j', x'⟩ h
    have h₁ (t : TopSimplex n) : induced (i j) (singularSimplex x t) =
        induced (i j') (singularSimplex x' t) := DFunLike.congr_fun (congrArg singularSimplex h) t
    have hC (j : J) (z : Space G (W j)) : ∃ w, z = Quotient.mk _ w ∧ c (i j w.2) = j := by
      induction z using Quotient.inductionOn with | _ z
      exact ⟨z, rfl, (hr j _).1 ⟨z.2, rfl⟩⟩
    obtain rfl : j = j' := by
      obtain ⟨w, hw, hw'⟩ := hC j (singularSimplex x default)
      obtain ⟨w', hx, hx'⟩ := hC j' (singularSimplex x' default)
      have h₂ := h₁ default
      rw [hw, hx] at h₂
      obtain ⟨g, hg⟩ := Quotient.exact h₂
      have h₃ : g • i j' w'.2 = i j w.2 := congrArg Prod.snd hg
      rw [← hw', ← hx', ← h₃, hc]
    refine congrArg (Sigma.mk j) (singularSimplex.injective (ContinuousMap.ext fun t ↦ ?_))
    have h₂ := h₁ t
    generalize singularSimplex x t = z at h₂ ⊢
    generalize singularSimplex x' t = z' at h₂ ⊢
    induction z using Quotient.inductionOn with | _ z
    induction z' using Quotient.inductionOn with | _ z'
    obtain ⟨g, hg⟩ := Quotient.exact h₂
    have h₃ : g • z'.1 = z.1 := congrArg Prod.fst hg
    have h₄ : g • i j z'.2 = i j z.2 := congrArg Prod.snd hg
    exact Quotient.sound ⟨g, Prod.ext h₃ ((hi j).injective (((i j).map_smul' g z'.2).trans h₄))⟩
  · intro ρ
    obtain ⟨e, he⟩ := exists_lift ((proj G X).comp (singularSimplex ρ))
    obtain ⟨f, hf⟩ := exists_continuous_mk_eq (F := X) e (singularSimplex ρ) fun t ↦ (he t).symm
    have h (t : TopSimplex n) : f t ∈ Set.range (i (c (f default))) :=
      (hr _ _).2 (hc' _ _ ((PathConnectedSpace.joined t default).map f.continuous))
    choose w hw using h
    have hw' : Continuous w := (hi _).continuous_iff.2 (f.continuous.congr fun t ↦ (hw t).symm)
    refine ⟨⟨c (f default), singularSimplex.symm ⟨fun t ↦ Quotient.mk _ (e t, w t),
      continuous_quotient_mk'.comp (by fun_prop)⟩⟩, singularSimplex.injective
        (ContinuousMap.ext fun t ↦ Eq.trans ?_ (hf t))⟩
    exact congrArg (fun x ↦ (Quotient.mk _ (e t, x) : Space G X)) (hw t)

variable (G X) in
/-- Two points are related if a translate of the second one lies in the path component of the
first one. -/
def componentOrbitSetoid : Setoid X where
  r x y := ∃ g : G, Joined x (g • y)
  iseqv :=
    { refl x := ⟨1, by rw [one_smul]⟩
      symm := by
        rintro x y ⟨g, h⟩
        refine ⟨g⁻¹, ?_⟩
        have h' := joined_smul g⁻¹ h
        rw [inv_smul_smul] at h'
        exact h'.symm
      trans := by
        rintro x y z ⟨g, h⟩ ⟨g', h'⟩
        refine ⟨g * g', ?_⟩
        rw [mul_smul]
        exact h.trans (joined_smul g h') }

variable (G X) in
/-- The set of orbits of path components of a `G`-space. -/
abbrev ComponentOrbits : Type := Quotient (componentOrbitSetoid G X)

/-- The union of an orbit of path components. -/
def componentOrbitSub (j : ComponentOrbits G X) : SubMulAction G X where
  carrier := {x | (Quotient.mk (componentOrbitSetoid G X) x) = j}
  smul_mem' g x hx := by
    refine Eq.trans (Quotient.sound ?_) hx
    exact ⟨g, Joined.refl _⟩

omit [IsTopologicalGroup G] in
/-- An orbit of path components is covered by the translates of the path component of each of its
points. -/
theorem exists_joined_componentOrbitSub {j : ComponentOrbits G X} (x₀ x : componentOrbitSub j) :
    ∃ g : G, Joined x₀ (g • x) := by
  obtain ⟨g, ⟨γ⟩⟩ : ∃ g : G, Joined x₀.1 (g • x.1) := Quotient.exact (x₀.2.trans x.2.symm)
  have h (t : unitInterval) : γ t ∈ componentOrbitSub j := by
    refine Eq.trans (Quotient.sound ⟨1, ?_⟩) x₀.2
    rw [one_smul]
    have : PathConnectedSpace unitInterval :=
      isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
    have h₁ := (PathConnectedSpace.joined t 0).map γ.continuous
    rwa [γ.source] at h₁
  exact ⟨g, ⟨⟨⟨fun t ↦ ⟨γ t, h t⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩⟩⟩

/-! ### The Leray–Hirsch theorem -/

variable (A : SubMulAction G F) {k : Type} [CommRing k] {ι : ℕ → Type} [∀ q, Fintype (ι q)]

local notation "kk" => ModuleCat.of k k

/-- The Leray–Hirsch theorem over `X_G`, if the translates of the path component of `x₀` cover
`X`. -/
theorem bijective_pairLerayHirsch_baseProjHom_of_joined
    (c : ∀ p, ι p → (pair (prodSub A X)).singularCohomology kk k kk p) (x₀ : X)
    (hX : ∀ x : X, ∃ g : G, Joined x₀ (g • x)) (e : MilnorJoin G)
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (baseFiberAt A e x₀) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopPair.singularCohomologyMap (baseFiberAt A e x₀) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch kk (pair (prodSub A X)) (baseProjHom G F X) c m) := by
  obtain ⟨e₀, he₀⟩ := exists_isFibre_baseFiberAt (k := k) A x₀ hX e
  exact (baseChartSystem A k x₀ hX).bijective_pairLerayHirsch he₀
    (fun q ↦ Basis.mk (hc q).1 (hc q).2) c (fun q i ↦ Basis.mk_apply (hc q).1 (hc q).2 i) m

/-- **The Leray–Hirsch theorem over `X_G`** (T. tom Dieck, *Transformation Groups*, III.(1.14)). Let
`G` be a topological group, `F` and `X` two `G`-spaces, `A ⊆ F` an invariant subset and `k` a
commutative ring. Let `c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely many classes in every degree. Let
`S ⊆ X` meet every orbit of path components, and for every `x ∈ S` let the classes restrict to a
basis of `H*(F, A; k)` on a fibre `y ↦ [e, (y, x)]`. Then the Leray–Hirsch map
`(a_{p,q,i}) ↦ ∑ pr^* a_{p,q,i} ⌣ c p i` is bijective in every degree. -/
theorem bijective_pairLerayHirsch_baseProjHom
    (c : ∀ p, ι p → (pair (prodSub A X)).singularCohomology kk k kk p) (S : Set X)
    (hS : ∀ x : X, ∃ s ∈ S, ∃ g : G, Joined s (g • x))
    (hc : ∀ x ∈ S, ∃ e : MilnorJoin G, ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (baseFiberAt A e x) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        TopPair.singularCohomologyMap (baseFiberAt A e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch kk (pair (prodSub A X)) (baseProjHom G F X) c m) := by
  let q : X → ComponentOrbits G X := Quotient.mk _
  have hq (g : G) (x : X) : q (g • x) = q x := Quotient.sound ⟨g, Joined.refl _⟩
  have hq' (x y : X) (h : Joined x y) : q x = q y :=
    Quotient.sound ⟨1, by rwa [one_smul]⟩
  let i (j : ComponentOrbits G X) : EquivariantMap G (componentOrbitSub j) X :=
    Volovikov.subMulActionIncl (componentOrbitSub j)
  let i' (j : ComponentOrbits G X) : EquivariantMap G (F × componentOrbitSub j) (F × X) :=
    ⟨⟨fun z ↦ (z.1, z.2.1), by fun_prop⟩, fun _ _ ↦ rfl⟩
  have hsub (j : ComponentOrbits G X) : ∀ z ∈ prodSub A (componentOrbitSub j),
      i' j z ∈ prodSub A X := fun _ h ↦ h
  refine bijective_pairLerayHirsch_of_decomposition (baseProjHom G F X)
    (fun j ↦ baseProjHom G F (componentOrbitSub j))
    (fun j ↦ inducedPair (prodSub A (componentOrbitSub j)) (prodSub A X) (i' j) (hsub j))
    (fun j ↦ TopCat.ofHom (induced (i j))) (fun j ↦ ?_) ?_ ?_ (fun j z hz ↦ ?_) c m fun j ↦ ?_
  · exact TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl
  · exact isSimplexDecomposition_induced i q (fun j ↦ IsEmbedding.subtypeVal) hq hq' fun j x ↦
      ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
  · refine isSimplexDecomposition_induced i' (fun z ↦ q z.2)
      (fun j ↦ IsEmbedding.id.prodMap IsEmbedding.subtypeVal) (fun g z ↦ hq g z.2)
      (fun x y h ↦ hq' _ _ (h.map continuous_snd)) fun j x ↦
        ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2.2, fun h ↦ ⟨(x.1, ⟨x.2, h⟩), rfl⟩⟩
  · induction z using Quotient.inductionOn with | _ z
    exact (mk_mem_range_incl _ z).2 ((mk_mem_range_incl (prodSub A X) (z.1, i' j z.2)).1 hz)
  · obtain ⟨x, hx⟩ := Quotient.exists_rep j
    obtain ⟨s, hs, g, hg⟩ := hS x
    have hsj : s ∈ componentOrbitSub j := Eq.trans (Quotient.sound ⟨g, hg⟩) hx
    obtain ⟨e, he⟩ := hc s hs
    refine bijective_pairLerayHirsch_baseProjHom_of_joined A _ (⟨s, hsj⟩ : componentOrbitSub j)
      (exists_joined_componentOrbitSub _) e (fun p ↦ ?_) m
    have h₁ : baseFiberAt A e (⟨s, hsj⟩ : componentOrbitSub j) ≫
        inducedPair (prodSub A (componentOrbitSub j)) (prodSub A X) (i' j) (hsub j) =
          baseFiberAt A e s :=
      TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
    have h₂ (l : ι p) : TopPair.singularCohomologyMap (baseFiberAt A e
        (⟨s, hsj⟩ : componentOrbitSub j)) p (TopPair.singularCohomologyMap
          (inducedPair (prodSub A (componentOrbitSub j)) (prodSub A X) (i' j) (hsub j)) p (c p l)) =
        TopPair.singularCohomologyMap (baseFiberAt A e s) p (c p l) := by
      rw [← h₁, TopPair.singularCohomologyMap_comp]
      rfl
    simp only [h₂]
    exact he p

end TopComb.JoinBorel
