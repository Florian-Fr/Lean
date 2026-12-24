module

public import TopComb.AcyclicCat.Nerve
public import TopComb.Trisp.SubdivisionMap

/-!
# Points of the realization of a nerve, and maps that are linear on simplices

A point of the realization `|N C|` of the nerve of a category `C` is given by a functor `x : K ⥤ C`
on a finite nonempty linearly ordered set `K`, a chain of composable arrows, and by weights with sum
`1` on the elements of `K` (`TopComb.AcyclicCat.nervePoint`). The description is compatible with
monotone maps of the sets `K`.

A map `|N E| → |N G|` that is linear on simplices is given by a chain of composable arrows of `G`
for every chain `F` of `E`, and by weights on this chain for every element of `F`
(`TopComb.AcyclicCat.LinearCarrier`). The theorem `LinearCarrier.isHomeomorph` is a combinatorial
criterion for such a map to be a homeomorphism.

These notions are used for the subdivision theorems of D. Kozlov, *Combinatorial Algebraic
Topology*, Sections 10.4 and 10.5.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Convexity Topology SSet

open scoped Simplicial

universe w v u v' u'

namespace TopComb.AcyclicCat

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-! ### Functors on posets -/

/-- Functors from a poset to a poset that agree on objects are equal. -/
theorem functor_ext_thin {K : Type*} [Category* K] {P : Type*} [Category* P] [Quiver.IsThin P]
    {F G : K ⥤ P} (h : ∀ k, F.obj k = G.obj k) : F = G :=
  CategoryTheory.Functor.ext (fun k => h k) fun _ _ _ => Subsingleton.elim _ _

/-- The simplices of the nerve of `C` that are given by a functor from a poset `P` to `C`. -/
@[simps]
def simplicesOfFunctor {P : Type w} [PartialOrder P] (a : P ⥤ C) : PosetSimplices P (nerve C) where
  app _ θ := θ.monotone.functor ⋙ a
  app_comp _ _ := rfl

section Point

variable {K L : Type w} [LinearOrder K] [LinearOrder L]

/-- **The point of `|N C|`** given by a functor `x : K ⥤ C` on a linearly ordered set `K` and by
weights `t` on `K`. -/
def nervePoint (x : K ⥤ C) (t : StdSimplex ℝ K) : |nerve C| :=
  (simplicesOfFunctor x).toRealization ⟨t, fun _ _ _ _ _ => le_total _ _⟩

/-- The points on a simplex of the nerve. -/
theorem nervePoint_fin {n : ℕ} (x : Fin (n + 1) ⥤ C) (t : StdSimplex ℝ (Fin (n + 1))) :
    nervePoint x t = SSet.toTopObjMk (X := nerve C) (n := n) x t := by
  refine Eq.trans ?_ ((simplicesOfFunctor x).toRealization_map OrderHom.id t)
  exact congrArg (simplicesOfFunctor x).toRealization (Subtype.ext (StdSimplex.map_id t).symm)

/-- Every family of weights on a linearly ordered set comes from interior weights of a simplex. -/
theorem exists_map_eq_weights (t : StdSimplex ℝ K) :
    ∃ (n : ℕ) (v : Fin (n + 1) →o K) (_ : StrictMono v) (s : StdSimplex ℝ (Fin (n + 1))),
      IsInterior s ∧ s.map v = t := by
  obtain ⟨n, v, hv, s, hs, h⟩ :=
    ChainPoint.exists_map_eq (P := K) ⟨t, fun _ _ _ _ _ => le_total _ _⟩
  exact ⟨n, v, hv, s, hs, congrArg Subtype.val h⟩

theorem nervePoint_map_fin {n : ℕ} (v : Fin (n + 1) →o K) (x : K ⥤ C)
    (s : StdSimplex ℝ (Fin (n + 1))) :
    nervePoint x (s.map v) = SSet.toTopObjMk (X := nerve C) (n := n) (v.monotone.functor ⋙ x) s :=
  (simplicesOfFunctor x).toRealization_map v s

/-- A point given by a restricted chain is the point of the chain with the image weights. -/
theorem nervePoint_comp {K : Type*} {L : Type*} [LinearOrder K] [LinearOrder L] (q : K →o L)
    (x : L ⥤ C) (t : StdSimplex ℝ K) :
    nervePoint (q.monotone.functor ⋙ x) t = nervePoint x (t.map q) := by
  obtain ⟨n, v, -, s, -, rfl⟩ := exists_map_eq_weights t
  rw [nervePoint_map_fin, StdSimplex.map_map]
  exact (nervePoint_map_fin (q.comp v) x s).symm

theorem continuous_nervePoint {K : Type*} [LinearOrder K] [Finite K] (x : K ⥤ C) :
    Continuous (nervePoint x) :=
  (simplicesOfFunctor x).continuous_toRealization.comp (continuous_id.subtype_mk _)

/-- Every point of `|N C|` is given by weights on a chain of composable arrows. -/
theorem exists_nervePoint_eq (z : |nerve C|) : ∃ (n : ℕ) (x : Fin (n + 1) ⥤ C)
    (t : StdSimplex ℝ (Fin (n + 1))), IsInterior t ∧ nervePoint x t = z := by
  obtain ⟨n, x, t, ht, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  exact ⟨n, x.1, t, ht, nervePoint_fin _ _⟩

/-- **The carrier of a point.** If positive weights on the chain `x` give an interior point of the
nondegenerate simplex `y`, then the chain `x` consists of members of `y`. -/
theorem exists_eq_comp_of_nervePoint_eq {K : Type*} [LinearOrder K] {x : K ⥤ C}
    {t : StdSimplex ℝ K} (ht : ∀ k, t.weights k ≠ 0) {n : ℕ} {y : Fin (n + 1) ⥤ C}
    (hy : (show (nerve C) _⦋n⦌ from y) ∈ (nerve C).nonDegenerate n)
    {s : StdSimplex ℝ (Fin (n + 1))} (hs : IsInterior s)
    (h : nervePoint x t = SSet.toTopObjMk (X := nerve C) (n := n) y s) :
    ∃ q : K →o Fin (n + 1), x = q.monotone.functor ⋙ y := by
  obtain ⟨m, v, hv, r, hr, rfl⟩ := exists_map_eq_weights t
  have hsurj : Function.Surjective v := fun k => by
    by_contra h'
    exact ht k (Finsupp.mapDomain_of_notMem_range _ _ h')
  let e : Fin (m + 1) ≃o K := hv.orderIsoOfSurjective v hsurj
  rw [nervePoint_map_fin] at h
  obtain ⟨l, p, _, y₀, hy₀⟩ :=
    (nerve C).exists_nonDegenerate (show (nerve C) _⦋m⦌ from v.monotone.functor ⋙ x)
  have h1 : (SSet.toTopObjMk y₀.1 (r.map p.toOrderHom) : |nerve C|) =
      SSet.toTopObjMk (X := nerve C) (n := n) y s :=
    ((SSet.toTopObjMk_map p y₀.1 r).symm.trans
      (congrArg (SSet.toTopObjMk (X := nerve C) · r) hy₀.symm)).trans h
  have h2 := toTopObjMk_injective_of_isInterior (y' := ⟨_, hy⟩)
    (isInterior_map_of_surjective hr (SimplexCategory.epi_iff_surjective.mp ‹Epi p›)) hs h1
  obtain rfl : l = n := congrArg Sigma.fst h2
  obtain rfl : y₀ = ⟨_, hy⟩ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
  refine ⟨p.toOrderHom.comp ⟨e.symm, e.symm.monotone⟩, ?_⟩
  have h3 : v.monotone.functor ⋙ x = p.toOrderHom.monotone.functor ⋙ y := hy₀
  have h4 : e.symm.monotone.functor ⋙ v.monotone.functor = 𝟭 K :=
    functor_ext_thin fun k => e.apply_symm_apply k
  calc x = (e.symm.monotone.functor ⋙ v.monotone.functor) ⋙ x := by rw [h4, Functor.id_comp]
    _ = e.symm.monotone.functor ⋙ (v.monotone.functor ⋙ x) := rfl
    _ = e.symm.monotone.functor ⋙ (p.toOrderHom.monotone.functor ⋙ y) := by rw [h3]
    _ = _ := rfl

end Point

/-! ### Affine maps of simplices -/

theorem map_affineMapMk {M N N' : Type*} (v : M → StdSimplex ℝ N) (q : N → N')
    (t : StdSimplex ℝ M) : (StdSimplex.affineMapMk v t).map q =
      StdSimplex.affineMapMk (fun i => (v i).map q) t := by
  rw [StdSimplex.affineMapMk_apply, map_iConvexComb, StdSimplex.affineMapMk_apply]
  rfl

theorem affineMapMk_map {M M' N : Type*} (v : M' → StdSimplex ℝ N) (q : M → M')
    (t : StdSimplex ℝ M) : StdSimplex.affineMapMk v (t.map q) =
      StdSimplex.affineMapMk (fun i => v (q i)) t := by
  rw [StdSimplex.affineMapMk_apply, iConvexComb_map, StdSimplex.affineMapMk_apply]

/-! ### Maps that are linear on simplices -/

variable {E : Type u} [Category.{v} E] {G : Type u'} [Category.{v'} G]

variable (E G) in
/-- Data for a map from `|N E|` to `|N G|` that is linear on simplices: for every chain `F` of
composable arrows of `E` a finite chain of composable arrows of `G` and for every member of `F` a
point with weights on this chain, compatible with the passage to subchains. -/
structure LinearCarrier where
  /-- The index set of the chain in `G`. -/
  K {k : ℕ} (F : Fin (k + 1) ⥤ E) : Type
  /-- The index set is linearly ordered. -/
  linearOrder {k : ℕ} (F : Fin (k + 1) ⥤ E) : LinearOrder (K F)
  /-- The index set is finite. -/
  finite {k : ℕ} (F : Fin (k + 1) ⥤ E) : Finite (K F)
  /-- The chain in `G`. -/
  chain {k : ℕ} (F : Fin (k + 1) ⥤ E) : K F ⥤ G
  /-- The image of a vertex. -/
  vertex {k : ℕ} (F : Fin (k + 1) ⥤ E) (i : Fin (k + 1)) : StdSimplex ℝ (K F)
  /-- Compatibility with subchains. -/
  exists_map {m k : ℕ} (θ : Fin (m + 1) →o Fin (k + 1)) (F : Fin (k + 1) ⥤ E) :
    ∃ q : K (θ.monotone.functor ⋙ F) →o K F,
      chain (θ.monotone.functor ⋙ F) = q.monotone.functor ⋙ chain F ∧
      ∀ i, (vertex (θ.monotone.functor ⋙ F) i).map q = vertex F (θ i)
  /-- Every member of the chain in `G` is used. -/
  exists_ne_zero {k : ℕ} (F : Fin (k + 1) ⥤ E) (j : K F) : ∃ i, (vertex F i).weights j ≠ 0

namespace LinearCarrier

attribute [instance] linearOrder finite

variable (Λ : LinearCarrier E G)

/-- **The map `|N E| → |N G|`** given by a linear carrier: on the simplex `F` it is the affine map
to the simplex `Λ.chain F` with the values `Λ.vertex F i` at the vertices. -/
def map : |nerve E| → |nerve G| :=
  realizationDesc fun n (F : Fin (n + 1) ⥤ E) t =>
    nervePoint (Λ.chain F) (StdSimplex.affineMapMk (Λ.vertex F) t)

theorem map_compatible (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : Fin (n + 1) ⥤ E)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    nervePoint (Λ.chain (θ.toOrderHom.monotone.functor ⋙ F))
        (StdSimplex.affineMapMk (Λ.vertex (θ.toOrderHom.monotone.functor ⋙ F)) t) =
      nervePoint (Λ.chain F) (StdSimplex.affineMapMk (Λ.vertex F) (t.map θ.toOrderHom)) := by
  obtain ⟨q, hq, hv⟩ := Λ.exists_map θ.toOrderHom F
  rw [hq, nervePoint_comp, map_affineMapMk, affineMapMk_map]
  simp only [hv]

theorem map_mk {n : ℕ} (F : Fin (n + 1) ⥤ E) (t : StdSimplex ℝ (Fin (n + 1))) :
    Λ.map (SSet.toTopObjMk (X := nerve E) (n := n) F t) =
      nervePoint (Λ.chain F) (StdSimplex.affineMapMk (Λ.vertex F) t) :=
  realizationDesc_mk (X := nerve E) (fun m n θ F t => Λ.map_compatible m n θ F t) F t

theorem continuous_map : Continuous Λ.map :=
  continuous_realizationDesc (X := nerve E) (fun m n θ F t => Λ.map_compatible m n θ F t)
    fun n (F : Fin (n + 1) ⥤ E) =>
      (continuous_nervePoint (Λ.chain F)).comp (StdSimplex.continuous_affineMapMk _)

theorem isLinearOnSimplices_map : IsLinearOnSimplices Λ.map := by
  intro n (F : Fin (n + 1) ⥤ E)
  have := Fintype.ofFinite (Λ.K F)
  have : Nonempty (Λ.K F) := (Λ.vertex F 0).nonempty
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (Λ.K F) = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (m + 1) ≃o Λ.K F := Fintype.orderIsoFinOfCardEq _ hm
  refine ⟨m, (e.monotone.functor ⋙ Λ.chain F : Fin (m + 1) ⥤ G),
    fun i => (Λ.vertex F i).map e.symm, fun t => ?_⟩
  refine (Λ.map_mk F t).trans ?_
  rw [← map_affineMapMk, ← nervePoint_map_fin ⟨e, e.monotone⟩, StdSimplex.map_map]
  refine congrArg _ ?_
  refine (StdSimplex.map_id _).symm.trans (congrArg (StdSimplex.map · _) ?_)
  exact funext fun k => (e.apply_symm_apply k).symm

/-- **A combinatorial criterion for homeomorphisms.** Let `Λ` be a linear carrier for functors to an
acyclic category `G`. Assume that for every nondegenerate chain `y` in `G` there are a finite poset
`P`, a functor `a : P ⥤ E` and a map `v` from `P` to the simplex with the vertices of `y` such that

* the affine extension of `v` is a bijection from the order complex of `P` to the simplex,
* `Λ` maps the chains of `P` to `y`, by the map `v`, and
* every chain of `E` that is mapped to `y` comes from `P`.

Then the map given by `Λ` is a homeomorphism, and `N E` is a subdivision of `N G`. -/
theorem isHomeomorph [IsAcyclicCat G]
    (H : ∀ (n : ℕ) (y : Fin (n + 1) ⥤ G), Function.Injective y.obj →
      ∃ (P : Type) (_ : PartialOrder P) (_ : Finite P) (a : P ⥤ E)
        (v : P → StdSimplex ℝ (Fin (n + 1))),
      (Function.Bijective fun x : ChainPoint P => StdSimplex.affineMapMk v x.1) ∧
      (∀ (k : ℕ) (θ : Fin (k + 1) →o P), ∃ q : Λ.K (θ.monotone.functor ⋙ a) →o Fin (n + 1),
        Λ.chain (θ.monotone.functor ⋙ a) = q.monotone.functor ⋙ y ∧
        ∀ i, (Λ.vertex (θ.monotone.functor ⋙ a) i).map q = v (θ i)) ∧
      ∀ (k : ℕ) (F : Fin (k + 1) ⥤ E) (q : Λ.K F →o Fin (n + 1)),
        Λ.chain F = q.monotone.functor ⋙ y →
        ∃ θ : Fin (k + 1) →o P, F = θ.monotone.functor ⋙ a) : IsHomeomorph Λ.map := by
  refine isHomeomorph_of_forall_nonDegenerate Λ.continuous_map fun n ⟨y, hy⟩ => ?_
  obtain ⟨P, _, _, a, v, hv, h1, h2⟩ := H n y ((mem_nonDegenerate_iff_injective y).mp hy)
  refine ⟨P, _, ‹_›, simplicesOfFunctor a, v, hv, fun x => ?_, fun z s hs hz => ?_⟩
  · obtain ⟨k, θ, -, t, -, rfl⟩ := x.exists_map_eq
    obtain ⟨q, hq, hqv⟩ := h1 k θ
    rw [PosetSimplices.toRealization_map]
    refine (Λ.map_mk (θ.monotone.functor ⋙ a) t).trans ?_
    refine (congrArg (nervePoint · _) hq).trans ((nervePoint_comp q y _).trans ?_)
    refine (nervePoint_fin (C := G) y _).trans (congrArg (SSet.toTopObjMk (X := nerve G) y) ?_)
    simp only [map_affineMapMk, hqv, ChainPoint.map_val, affineMapMk_map]
  · obtain ⟨k, F, t, ht, rfl⟩ := exists_nervePoint_eq z
    have hz' : nervePoint (Λ.chain F) (StdSimplex.affineMapMk (Λ.vertex F) t) =
        SSet.toTopObjMk (X := nerve G) (n := n) y s := by
      rw [← Λ.map_mk, ← nervePoint_fin]
      exact hz
    have hw (j : Λ.K F) : (StdSimplex.affineMapMk (Λ.vertex F) t).weights j ≠ 0 := by
      obtain ⟨i, hi⟩ := Λ.exists_ne_zero F j
      rw [StdSimplex.weights_affineMapMk_apply]
      have h0 (l : Fin (k + 1)) : 0 ≤ t.weights l * (Λ.vertex F l).weights j :=
        mul_nonneg (StdSimplex.weights_nonneg l) (StdSimplex.weights_nonneg j)
      exact (Finset.sum_pos' (fun l _ => h0 l) ⟨i, Finset.mem_univ i, mul_pos (ht i)
        (lt_of_le_of_ne (StdSimplex.weights_nonneg j) hi.symm)⟩).ne'
    obtain ⟨q, hq⟩ := exists_eq_comp_of_nervePoint_eq hw hy hs hz'
    obtain ⟨θ, rfl⟩ := h2 k F q hq
    exact ⟨.map θ t, ((simplicesOfFunctor a).toRealization_map θ t).trans
      (nervePoint_fin _ _).symm⟩

end LinearCarrier

end TopComb.AcyclicCat
