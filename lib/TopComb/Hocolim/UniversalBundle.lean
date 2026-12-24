module

public import TopComb.Hocolim.ArrowColimit
public import TopComb.Hocolim.HomotopyColimit
public import TauCeti.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex

/-!
# The trisps `BG` and `EG` of a group

For a group `G` (with the discrete topology), `BG` is the nerve of the arrow picture of `G`
(`TopComb.ArrowPicture.ofGroup`), and `EG` is the trisp whose `n`-simplices are the sequences
`(e₀, …, eₙ)` of elements of `G`; faces are given by omitting elements. The group `G` acts on `EG`
by `h • (e₀, …, eₙ) = (e₀ h⁻¹, …, eₙ h⁻¹)`, and the map `EG → BG` that takes `(e₀, …, eₙ)` to the
sequence of the arrows `eᵢ eᵢ₋₁⁻¹` is invariant.

The space of `EG` is contractible (`TopComb.contractibleSpace_universalSpace`). The space of `BG` is
the quotient of the space of `EG` by the action of `G`; this is the case of a point in
`TopComb.Hocolim.Borel`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Example 15.9 (6).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Topology Convexity TopComb.GluingData

open scoped unitInterval Simplicial

namespace TopComb

variable (G : Type u)

/-- **The trisp `EG`**: the `n`-simplices are the sequences of `n + 1` elements of `G`, and faces
are given by omitting elements. -/
def universalGluing : GluingData.{u} :=
  .ofFaces (fun n => Fin (n + 1) → G) (fun f e i => e (f i)) (fun _ _ _ => rfl) fun _ => rfl

/-- **The space of `EG`.** -/
abbrev UniversalSpace : Type u := (universalGluing G).Space

variable {G}

theorem universalGluing_map {m n : ℕ} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (e : Fin (n + 1) → G) :
    ((universalGluing G).map f.op e : Fin (m + 1) → G) =
      fun i => e (SemiSimplexCategory.homEquiv f i) := rfl

theorem universalGluing_face {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (e : Fin (n + 1) → G) :
    (face (S := universalGluing G) f e : Fin (m + 1) → G) = fun i => e (f.toOrderHom i) := rfl

/-! ### Contractibility -/

/-- The segment from a point of a simplex to a vertex. -/
def vertexSegment {M : Type*} (m : M) (r : I) (t : StdSimplex ℝ M) : StdSimplex ℝ M :=
  convexCombPair (R := ℝ) (σ r) r (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) t
    (.single m)

theorem continuous_vertexSegment {M : Type*} (m : M) :
    Continuous fun p : I × StdSimplex ℝ M => vertexSegment m p.1 p.2 :=
  StdSimplex.continuous_uncurry_convexCombPair (.single m)

theorem vertexSegment_zero {M : Type*} (m : M) (t : StdSimplex ℝ M) : vertexSegment m 0 t = t := by
  simp [vertexSegment]

theorem vertexSegment_one {M : Type*} (m : M) (t : StdSimplex ℝ M) :
    vertexSegment m 1 t = .single m := by
  simp [vertexSegment]

theorem map_vertexSegment {M N : Type*} (g : M → N) (m : M) (r : I) (t : StdSimplex ℝ M) :
    (vertexSegment m r t).map g = vertexSegment (g m) r (t.map g) := by
  rw [vertexSegment, (StdSimplex.isAffineMap_map ℝ g).map_convexCombPair, StdSimplex.map_single]
  rfl

theorem continuous_coneAux (n : ℕ) : Continuous fun p : I × StdSimplex ℝ (Fin (n + 1)) =>
    ((p.1, p.2.map Fin.succ) : I × StdSimplex ℝ (Fin (n + 2))) := by
  have h : Continuous fun t : StdSimplex ℝ (Fin (n + 1)) =>
      (t.map Fin.succ : StdSimplex ℝ (Fin (n + 2))) := StdSimplex.continuous_map ℝ _
  exact continuous_fst.prodMk (h.comp continuous_snd)

theorem continuous_cone (n : ℕ) : Continuous fun p : I × StdSimplex ℝ (Fin (n + 1)) =>
    vertexSegment (0 : Fin (n + 2)) p.1 (p.2.map Fin.succ) := by
  have := (continuous_vertexSegment (0 : Fin (n + 2))).comp (continuous_coneAux n)
  simpa only [Function.comp_def] using this

/-- The point of the cone over a simplex: at `0` it is the point `t` of the face opposite to the
first vertex, and at `1` it is the first vertex. -/
def vertexCone {n : ℕ} : C(I × StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) where
  toFun p := vertexSegment (0 : Fin (n + 2)) p.1 (p.2.map Fin.succ)
  continuous_toFun := continuous_cone n

theorem vertexCone_zero {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) :
    vertexCone (0, t) = t.map Fin.succ := vertexSegment_zero _ _

theorem vertexCone_one {n : ℕ} (t : StdSimplex ℝ (Fin (n + 1))) :
    vertexCone (1, t) = .single 0 := vertexSegment_one _ _

/-- The extension of an order embedding by the first elements. -/
def consHom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.cases 0 fun i => (f.toOrderHom i).succ, by
    intro i j h
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ j =>
        exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

instance {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] : Mono (consHom f) :=
  SimplexCategory.mono_iff_injective.mpr fun i j h => by
    have hf := SimplexCategory.mono_iff_injective.mp ‹Mono f›
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd h.symm (Fin.succ_ne_zero _)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (Fin.succ_ne_zero _)
      | succ j => exact congrArg Fin.succ (hf (Fin.succ_injective _ h))

theorem vertexCone_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (r : I) (t : StdSimplex ℝ (Fin (m + 1))) :
    vertexCone (r, t.map f.toOrderHom) = (vertexCone (r, t)).map (consHom f).toOrderHom := by
  refine Eq.trans ?_ (map_vertexSegment (consHom f).toOrderHom 0 r (t.map Fin.succ)).symm
  refine congrArg (vertexSegment (M := Fin (n + 2)) 0 r) ?_
  exact (StdSimplex.map_map t _ _).trans
    (StdSimplex.map_map t Fin.succ (consHom f).toOrderHom).symm

variable (G)

/-- The contraction of `EG` at a fixed time. -/
def contractionAt [One G] (r : I) : (universalGluing G).Space ⟶ (universalGluing G).Space :=
  spaceDesc (fun n e => ⟨fun t => point (S := universalGluing G) (n := n + 1)
      (Fin.cons 1 e : Fin (n + 2) → G) (vertexCone (r, t)),
      (continuous_point _).comp (vertexCone.continuous.comp (by fun_prop))⟩)
    fun m n f _ e t => by
      refine Eq.trans ?_ ((point_face (S := universalGluing G) (consHom f)
        (Fin.cons 1 e : Fin (n + 2) → G) (vertexCone (r, t))).trans
          (congrArg _ (vertexCone_map f r t).symm))
      refine congrArg (fun e' : Fin (m + 2) → G =>
        point (S := universalGluing G) (n := m + 1) e' (vertexCone (r, t))) ?_
      ext i
      cases i using Fin.cases <;> rfl

theorem contractionAt_point [One G] (r : I) {n : ℕ} (e : Fin (n + 1) → G) (t) :
    contractionAt G r (point (S := universalGluing G) (n := n) e t) =
      point (S := universalGluing G) (n := n + 1) (Fin.cons 1 e : Fin (n + 2) → G)
        (vertexCone (r, t)) := spaceDesc_point _ _ _ _

instance (n : ℕ) : DiscreteTopology ((universalGluing G).discrete.obj (op ⦋n⦌ₛ)) := ⟨rfl⟩

/-- The cone over a simplex of `EG` with the vertex `1`. -/
def consOne [One G] {n : ℕ} (e : (universalGluing G).discrete.obj (op ⦋n⦌ₛ)) :
    (universalGluing G).discrete.obj (op ⦋n + 1⦌ₛ) :=
  (Fin.cons 1 (e : Fin (n + 1) → G) : Fin (n + 2) → G)

theorem continuous_contractionAt [One G] :
    Continuous fun p : I × UniversalSpace G => contractionAt G p.1 p.2 := by
  refine (FatRealization.isQuotientMap_point
    (X := (universalGluing G).discrete)).continuous_lift_prod_right
      (g := fun p : I × UniversalSpace G => contractionAt G p.1 p.2) ?_
  rw [← (Homeomorph.prodComm _ _).comp_continuous_iff',
    ← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff', continuous_sigma_iff]
  intro n
  have h : Continuous fun q : ((universalGluing G).discrete.obj (op ⦋n⦌ₛ) ×
      StdSimplex ℝ (Fin (n + 1))) × I => (consOne G q.1.1, vertexCone (q.2, q.1.2)) :=
    ((continuous_of_discreteTopology (f := consOne G)).comp
      (continuous_fst.comp continuous_fst)).prodMk (vertexCone.continuous.comp (by fun_prop))
  refine ((FatRealization.continuous_point (X := (universalGluing G).discrete) (n + 1)).comp
    h).congr fun q => ?_
  exact (contractionAt_point G q.2 q.1.1 q.1.2).symm

/-- **The contraction of `EG`** to the vertex `1`. -/
def contraction [One G] : (ContinuousMap.id (UniversalSpace G)).Homotopy
    (.const _ (point (S := universalGluing G) (n := 0) (fun _ => 1) (.single 0))) where
  toFun p := contractionAt G p.1 p.2
  continuous_toFun := continuous_contractionAt G
  map_zero_left z := by
    obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
    refine (contractionAt_point G 0 e t).trans ?_
    rw [vertexCone_zero]
    exact (point_face (S := universalGluing G) (SimplexCategory.δ 0)
      (Fin.cons 1 e : Fin (n + 2) → G) t).symm
  map_one_left z := by
    obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
    refine (contractionAt_point G 1 e t).trans ?_
    rw [vertexCone_one]
    refine Eq.trans ?_ (point_face (S := universalGluing G) (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
      (Fin.cons 1 e : Fin (n + 2) → G) (.single 0)).symm
    exact congrArg (point (S := universalGluing G) (n := n + 1) (Fin.cons 1 e : Fin (n + 2) → G))
      (StdSimplex.map_single (R := ℝ) (0 : Fin 1)
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).toOrderHom).symm

/-- **The space of `EG` is contractible.** -/
instance contractibleSpace_universalSpace [One G] : ContractibleSpace (UniversalSpace G) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contraction G⟩⟩

/-! ### The action of the group -/

section Action

variable {G} [Group G]

/-- The automorphism of the trisp `EG` given by an element `h` of `G`: it takes `(e₀, …, eₙ)` to
`(e₀ h⁻¹, …, eₙ h⁻¹)`. -/
def universalShift (h : G) : universalGluing G ⟶ universalGluing G where
  app n := ↾fun (e : Fin (n.unop.len + 1) → G) i => e i * h⁻¹
  naturality _ _ _ := rfl

theorem universalShift_app (h : G) {n : ℕ} (e : Fin (n + 1) → G) :
    ((universalShift h).app (op ⦋n⦌ₛ) e : Fin (n + 1) → G) = fun i => e i * h⁻¹ := rfl

/-- **The action of `G` on `EG`.** -/
instance : MulAction G (UniversalSpace G) where
  smul h := spaceMap (universalShift h)
  one_smul z := by
    obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
    refine (spaceMap_point (universalShift 1) (n := n) e t).trans ?_
    refine congrArg (fun e : Fin (n + 1) → G => point (S := universalGluing G) (n := n) e t) ?_
    exact funext fun i => (congrArg _ inv_one).trans (mul_one _)
  mul_smul h k z := by
    obtain ⟨n, e, t, rfl⟩ := exists_point (S := universalGluing G) z
    refine (spaceMap_point (universalShift (h * k)) (n := n) e t).trans ?_
    refine Eq.trans ?_ ((congrArg (spaceMap (universalShift h))
      (spaceMap_point (universalShift k) (n := n) e t)).trans
        (spaceMap_point (universalShift h) (n := n) _ t)).symm
    refine congrArg (fun e : Fin (n + 1) → G => point (S := universalGluing G) (n := n) e t) ?_
    exact funext fun i => (congrArg _ (mul_inv_rev h k)).trans (mul_assoc _ _ _).symm

theorem smul_universalPoint (h : G) {n : ℕ} (e : Fin (n + 1) → G) (t : StdSimplex ℝ (Fin (n + 1))) :
    h • (point (S := universalGluing G) (n := n) e t : UniversalSpace G) =
      point (S := universalGluing G) (n := n) (fun i => e i * h⁻¹ : Fin (n + 1) → G) t :=
  spaceMap_point (universalShift h) (n := n) e t

instance : ContinuousConstSMul G (UniversalSpace G) :=
  ⟨fun h => (spaceMap (universalShift h)).hom.continuous⟩

/-! ### The map to `BG` -/

/-- The composable sequence with the arrows `eᵢ eᵢ₋₁⁻¹`, all of whose compositions are given by
`eⱼ eᵢ⁻¹`. -/
def quotientChain {n : ℕ} (e : Fin (n + 1) → G) : (ArrowPicture.ofGroup G).Chain n where
  obj _ := PUnit.unit
  hom i j _ := e j * (e i)⁻¹
  comp i j k _ _ := congrArg some (by
    group)

variable (G) in
/-- **The map of trisps `EG → BG`.** -/
def universalProjection : universalGluing G ⟶ (ArrowPicture.ofGroup G).nerve where
  app n := ↾fun (e : Fin (n.unop.len + 1) → G) => quotientChain e
  naturality _ _ _ := rfl

theorem universalProjection_app {n : ℕ} (e : Fin (n + 1) → G) :
    ((universalProjection G).app (op ⦋n⦌ₛ) e : (ArrowPicture.ofGroup G).Chain n) =
      quotientChain e := rfl

/-- Every simplex of `BG` is the image of a simplex of `EG` that begins with `1`. -/
theorem exists_quotientChain {n : ℕ} (c : (ArrowPicture.ofGroup G).Chain n) :
    ∃ e : Fin (n + 1) → G, e 0 = 1 ∧ quotientChain e = c := by
  obtain ⟨o, m, hm⟩ := c
  let e (i : Fin (n + 1)) : G := if h : 0 < i then m 0 i h else 1
  refine ⟨e, dite_eq_right (lt_irrefl _), ?_⟩
  have key : ∀ i j (h : i < j), e j * (e i)⁻¹ = m i j h := by
    intro i j h
    have hj : 0 < j := (Fin.zero_le i).trans_lt h
    have ej : e j = m 0 j hj := dite_eq_left hj
    obtain hi | rfl := (Fin.zero_le i).lt_or_eq'
    · have ei : e i = m 0 i hi := dite_eq_left hi
      have := Option.some.inj (hm 0 i j hi h)
      rw [ej, ei]
      exact mul_inv_eq_of_eq_mul this.symm
    · have ei : e 0 = 1 := dite_eq_right (lt_irrefl _)
      rw [ei, inv_one, mul_one]
      exact ej
  refine ArrowPicture.Chain.toSeq_injective ?_
  exact congrArg (ArrowPicture.ArrowSeq.mk o) (funext fun i => key _ _ _)

/-- Two simplices of `EG` have the same image in `BG` exactly when they differ by an element of
`G`. -/
theorem quotientChain_eq_iff {n : ℕ} {e e' : Fin (n + 1) → G} :
    quotientChain e = quotientChain e' ↔ ∀ i, e i * (e 0)⁻¹ = e' i * (e' 0)⁻¹ := by
  constructor
  · intro h i
    obtain hi | rfl := (Fin.zero_le i).lt_or_eq'
    · have h' := eq_of_heq (ArrowPicture.Chain.mk.inj h).2
      exact congrFun (congrFun (congrFun h' 0) i) hi
    · rw [mul_inv_cancel, mul_inv_cancel]
  · intro h
    refine ArrowPicture.Chain.toSeq_injective ?_
    refine congrArg (ArrowPicture.ArrowSeq.mk _) (funext fun i => ?_)
    have h₁ := h i.succ
    have h₂ := h i.castSucc
    calc e i.succ * (e i.castSucc)⁻¹
        = e i.succ * (e 0)⁻¹ * (e i.castSucc * (e 0)⁻¹)⁻¹ := by group
      _ = e' i.succ * (e' i.castSucc)⁻¹ := by rw [h₁, h₂]; group

end Action

end TopComb
