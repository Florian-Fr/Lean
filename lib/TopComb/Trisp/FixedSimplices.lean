module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import TopComb.Trisp.Separation

/-!
# Fixed points of maps of realizations

Let `T : X ⟶ X` be a map of simplicial sets. The simplices that are fixed by `T` form a subcomplex
`TopComb.fixedSubcomplex T` of `X`. The inclusion of this subcomplex induces a closed embedding of
the realizations whose image is the set of the points of `|X|` that are fixed by `|T|`
(`TopComb.isClosedEmbedding_fixedSubcomplex`, `TopComb.range_toTop_fixedSubcomplex`,
`TopComb.fixedSubcomplexHomeomorph`).

The proof uses that every point of `|X|` is an interior point of exactly one nondegenerate simplex.
Every monomorphism of simplicial sets induces a closed embedding of the realizations
(`TopComb.isClosedEmbedding_toTop_map`).

No finiteness condition is needed, and `T` does not have to be invertible.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Proposition 14.19.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology SSet Simplicial

namespace TopComb

open GluingData

variable {X Y : SSet.{u}}

/-! ### Monomorphisms -/

section Mono

variable (f : X ⟶ Y) [Mono f]

/-- A monomorphism of simplicial sets induces an injective map of the realizations. -/
theorem injective_toTop_map : Function.Injective (SSet.toTop.map f) := by
  intro a b hab
  obtain ⟨m, x, s, hs, rfl⟩ := exists_toTopObjMk_nonDegenerate a
  obtain ⟨n, x', t, ht, rfl⟩ := exists_toTopObjMk_nonDegenerate b
  rw [SSet.toTop_map_toTopObjMk, SSet.toTop_map_toTopObjMk] at hab
  have h := toTopObjMk_injective_of_isInterior (X := Y)
    (y := ⟨f.app _ x.1, (nonDegenerate_iff_of_mono f _).2 x.2⟩)
    (y' := ⟨f.app _ x'.1, (nonDegenerate_iff_of_mono f _).2 x'.2⟩) hs ht hab
  obtain rfl : m = n := congrArg Sigma.fst h
  have h' := eq_of_heq (Sigma.mk.inj h).2
  obtain rfl : s = t := congrArg Prod.snd h'
  have h₁ : f.app _ x.1 = f.app _ x'.1 := congrArg (fun p => p.1.1) h'
  rw [(mono_iff_injective (f.app (op ⦋m⦌))).1 inferInstance h₁]

/-- If a point of the simplex `y` lies in the image of the realization of `X`, then it lies in a
face of `y` that is a simplex of `X`. -/
theorem exists_face_of_toTop_map_eq {n : ℕ} {y : Y _⦋n⦌} {t : StdSimplex ℝ (Fin (n + 1))} {z : |X|}
    (h : SSet.toTop.map f z = SSet.toTopObjMk y t) :
    ∃ (m : ℕ) (_ : m ≤ n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋m⦌) (u : StdSimplex ℝ (Fin (m + 1))),
      f.app _ x = Y.map θ.op y ∧ u.map θ.toOrderHom = t ∧ SSet.toTopObjMk x u = z := by
  obtain ⟨m, θ, hθ, u, hu, rfl⟩ := exists_isInterior_map t
  obtain ⟨k, p, hp, y₀, hy₀⟩ := Y.exists_nonDegenerate (Y.map θ.op y)
  obtain ⟨l, x₀, s, hs, rfl⟩ := exists_toTopObjMk_nonDegenerate z
  replace h := ((SSet.toTop_map_toTopObjMk f x₀.1 s).symm.trans h).trans
    ((SSet.toTopObjMk_map θ y u).symm.trans ((congrArg (SSet.toTopObjMk · u) hy₀).trans
      (SSet.toTopObjMk_map p y₀.1 u)))
  have h₁ := toTopObjMk_injective_of_isInterior (X := Y)
    (y := ⟨f.app _ x₀.1, (nonDegenerate_iff_of_mono f _).2 x₀.2⟩) (y' := y₀) hs
    (isInterior_map_of_surjective hu (SimplexCategory.epi_iff_surjective.1 hp)) h
  obtain rfl : l = k := congrArg Sigma.fst h₁
  have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
  have h₃ : f.app _ x₀.1 = y₀.1 := congrArg (fun p => p.1.1) h₂
  have h₄ : s = u.map p.toOrderHom := congrArg Prod.snd h₂
  refine ⟨m, SimplexCategory.len_le_of_mono θ, θ, X.map p.op x₀.1, u, ?_, rfl, ?_⟩
  · rw [NatTrans.naturality_apply, h₃, hy₀]
  · exact (SSet.toTopObjMk_map p x₀.1 u).trans (congrArg _ h₄.symm)

/-- **A monomorphism of simplicial sets induces a closed embedding of the realizations.** -/
theorem isClosedEmbedding_toTop_map : IsClosedEmbedding (SSet.toTop.map f) := by
  refine .of_continuous_injective_isClosedMap (SSet.toTop.map f).hom.continuous
    (injective_toTop_map f) fun A hA => realization_isClosed_iff.2 fun n y => ?_
  have h₁ : SSet.toTopObjMk y ⁻¹' (SSet.toTop.map f '' A) =
      ⋃ p : Σ m : Fin (n + 1), (⦋(m : ℕ)⦌ ⟶ ⦋n⦌), (StdSimplex.map p.2.toOrderHom) ''
        {u | ∃ x : X _⦋(p.1 : ℕ)⦌, f.app _ x = Y.map p.2.op y ∧ SSet.toTopObjMk x u ∈ A} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨m, hm, θ, x, u, hx, hu, rfl⟩ := exists_face_of_toTop_map_eq f h
      exact ⟨⟨⟨m, Nat.lt_succ_of_le hm⟩, θ⟩, u, ⟨x, hx, hz⟩, hu⟩
    · rintro ⟨p, u, ⟨x, hx, hu⟩, rfl⟩
      refine ⟨_, hu, ?_⟩
      exact (SSet.toTop_map_toTopObjMk f x u).trans ((congrArg (SSet.toTopObjMk · u) hx).trans
        (SSet.toTopObjMk_map p.2 y u))
  rw [h₁]
  refine isClosed_iUnion_of_finite fun p => ?_
  have : CompactSpace (StdSimplex ℝ (Fin ((p.1 : ℕ) + 1))) := inferInstance
  suffices h₂ : IsClosed (Set.ofPred fun u : StdSimplex ℝ (Fin ((p.1 : ℕ) + 1)) =>
      ∃ x : X _⦋(p.1 : ℕ)⦌, f.app _ x = Y.map p.2.op y ∧ SSet.toTopObjMk x u ∈ A) from
    (h₂.isCompact.image (StdSimplex.continuous_map ℝ _)).isClosed
  by_cases hp : ∃ x : X _⦋(p.1 : ℕ)⦌, f.app _ x = Y.map p.2.op y
  · obtain ⟨x, hx⟩ := hp
    convert hA.preimage (SSet.continuous_toTopObjMk x) using 1
    ext u
    constructor
    · rintro ⟨x', hx', hu⟩
      obtain rfl := (mono_iff_injective (f.app (op ⦋(p.1 : ℕ)⦌))).1 inferInstance
        (hx'.trans hx.symm)
      exact hu
    · exact fun hu => ⟨x, hx, hu⟩
  · convert isClosed_empty (X := StdSimplex ℝ (Fin ((p.1 : ℕ) + 1))) using 1
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨x, hx, -⟩ := hu
    exact hp ⟨x, hx⟩

end Mono

/-! ### Fixed simplices -/

variable (T : X ⟶ X)

/-- **The subcomplex of the simplices that are fixed by `T`.** -/
def fixedSubcomplex : X.Subcomplex where
  obj n := {x | T.app n x = x}
  map {m n} θ x hx := by
    change T.app n (X.map θ x) = X.map θ x
    have h : T.app m x = x := hx
    rw [NatTrans.naturality_apply, h]

/-- The simplices of the fixed subcomplex. -/
theorem mem_fixedSubcomplex {n : SimplexCategoryᵒᵖ} {x : X.obj n} :
    x ∈ (fixedSubcomplex T).obj n ↔ T.app n x = x := Iff.rfl

/-- The inclusion of the fixed simplices induces a closed embedding of the realizations. -/
theorem isClosedEmbedding_fixedSubcomplex :
    IsClosedEmbedding (SSet.toTop.map (fixedSubcomplex T).ι) :=
  isClosedEmbedding_toTop_map _

/-- **The realization of the subcomplex of the fixed simplices is the set of the fixed points of the
realization of `T`.** -/
theorem range_toTop_fixedSubcomplex :
    Set.range (SSet.toTop.map (fixedSubcomplex T).ι) = Function.fixedPoints (SSet.toTop.map T) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have h : (fixedSubcomplex T).ι ≫ T = (fixedSubcomplex T).ι := by
      ext n x
      exact x.2
    exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) w).symm.trans
      (congrArg (fun f => SSet.toTop.map f w) h)
  · intro h
    obtain ⟨n, x, t, ht, rfl⟩ := exists_toTopObjMk_nonDegenerate z
    have h₀ : SSet.toTop.map T (SSet.toTopObjMk x.1 t) = SSet.toTopObjMk x.1 t := h
    obtain ⟨k, p, hp, y, hy⟩ := X.exists_nonDegenerate (T.app _ x.1)
    replace h₀ := ((congrArg (SSet.toTopObjMk · t) hy).trans
      (SSet.toTopObjMk_map p y.1 t)).symm.trans ((SSet.toTop_map_toTopObjMk T x.1 t).symm.trans h₀)
    have h₁ := toTopObjMk_injective_of_isInterior (y := y) (y' := x)
      (isInterior_map_of_surjective ht (SimplexCategory.epi_iff_surjective.1 hp)) ht h₀
    obtain rfl : k = n := congrArg Sigma.fst h₁
    obtain rfl : y = x := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h₁).2)
    have h₂ : T.app _ y.1 = y.1 := by
      rw [hy, SimplexCategory.eq_id_of_epi p, op_id, X.map_id]
      rfl
    exact ⟨SSet.toTopObjMk (X := ((fixedSubcomplex T : X.Subcomplex) : SSet.{u})) ⟨y.1, h₂⟩ t,
      SSet.toTop_map_toTopObjMk (fixedSubcomplex T).ι _ t⟩

/-- The homeomorphism between the realization of the subcomplex of the fixed simplices and the space
of the fixed points. -/
def fixedSubcomplexHomeomorph :
    |((fixedSubcomplex T : X.Subcomplex) : SSet.{u})| ≃ₜ Function.fixedPoints (SSet.toTop.map T) :=
  (isClosedEmbedding_fixedSubcomplex T).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_toTop_fixedSubcomplex T))

end TopComb
