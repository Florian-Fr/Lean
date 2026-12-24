module

public import TopComb.Mackey.GlobalBurnside
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The global induction category of finite groups

The objects of the category `GlobalGroup` are the finite groups, the morphisms from `G` to `H` are
the elements of `U(G, H)`, and the composition is given by the balanced product
`(X, Y) ↦ X ×_H Y`. Contravariant additive functors from this category to abelian groups are global
Mackey functors: every morphism is a combination of composites of an induction and a restriction
along a homomorphism, see `bundleHom_eq_comp`.

The Burnside ring is the example `globalBurnside`: a `(G, H)`-set `E` with free action of `H`
induces `A(H) → A(G)`, `[X] ↦ [E ×_H X]`. For the bundle `E = G ×_K H` over `G/K` which belongs to a
homomorphism `φ : K → H` this is the restriction along `φ` followed by the induction from `K` to
`G`, see `tensorHom_graph`.
-/

@[expose] public section

noncomputable section

open MulAction CategoryTheory

namespace TopComb.GlobalMackey

open BurnsideRing

universe u

/-- The objects of the global induction category: the finite groups. -/
structure GlobalGroup : Type (u + 1) where
  /-- The underlying type of the group. -/
  carrier : Type u
  /-- The group structure. -/
  [group : Group carrier]
  /-- The group is finite. -/
  [finite : Finite carrier]

attribute [instance] GlobalGroup.group GlobalGroup.finite

/-- The global induction category: the morphisms from `G` to `H` are the elements of `U(G, H)`, and
the composition is the balanced product. -/
instance : Category.{u} GlobalGroup.{u} where
  Hom G H := rightFreePart G.carrier H.carrier
  id G := ⟨classOf (Translation G.carrier), classOf_mem_rightFreePart rightFree_translation⟩
  comp x y := ⟨bisetComp x.1 y.1, bisetComp_mem_rightFreePart x.2 y.2⟩
  id_comp x := Subtype.ext (bisetComp_one_left x.1)
  comp_id x := Subtype.ext (bisetComp_one_right x.1)
  assoc x y z := Subtype.ext (bisetComp_assoc x.1 y.1 z.1)

/-- The morphism groups of the global induction category are the groups `U(G, H)`. -/
instance : Preadditive GlobalGroup.{u} where
  homGroup G H := inferInstanceAs (AddCommGroup (rightFreePart G.carrier H.carrier))
  add_comp _ _ _ x x' y := Subtype.ext (by
    change bisetComp (x.1 + x'.1) y.1 = bisetComp x.1 y.1 + bisetComp x'.1 y.1
    rw [map_add, AddMonoidHom.add_apply])
  comp_add _ _ _ x y y' := Subtype.ext (map_add (bisetComp x.1) y.1 y'.1)

section Factorization

variable {G H : Type*} [Group G] [Group H]

lemma mk_graph_eq_iff {K : Subgroup G} {φ : K →* H} {a b : G × H} :
    (a : (G × H) ⧸ graphSubgroup K φ) = b ↔ ∃ k : K, b = (a.1 * k, a.2 * φ k) := by
  rw [QuotientGroup.eq, mem_graphSubgroup]
  refine exists_congr fun k => ?_
  rw [Prod.ext_iff]
  refine and_congr ?_ ?_
  · exact eq_inv_mul_iff_mul_eq.trans eq_comm
  · exact eq_inv_mul_iff_mul_eq.trans eq_comm

/-- The bundle `G ×_K H` over `G/K` is the balanced product over `K` of the group `G` with the
actions of `G` and `K` by translation, and of the group `H` with the action of `K` by `φ`. -/
def graphFactorization (K : Subgroup G) (φ : K →* H) :
    GSetEquiv (G × H)
      (Balanced (G := G) (K := H) K ((G × K) ⧸ graphSubgroup K (MonoidHom.id K))
        ((K × H) ⧸ φ.graph)) ((G × H) ⧸ graphSubgroup K φ) where
  toFun := Balanced.map
    (Quotient.map₂ (fun a b => (a.1 * (a.2 : G)⁻¹, b.2 * (φ b.1)⁻¹))
      (fun a a' ha b b' hb => by
        obtain ⟨k, rfl⟩ := mk_graph_eq_iff.mp (Quotient.sound ha)
        have h1 : φ (b.1⁻¹ * b'.1) = b.2⁻¹ * b'.2 :=
          MonoidHom.mem_graph.mp (QuotientGroup.leftRel_apply.mp hb)
        refine QuotientGroup.leftRel_apply.mpr (mem_graphSubgroup.mpr ⟨1, ?_, ?_⟩)
        · change (1 : G) = (a.1 * (a.2 : G)⁻¹)⁻¹ * (a.1 * k * ((a.2 : G) * k)⁻¹)
          group
        · rw [map_mul, map_inv] at h1
          have h2 : b'.2 = b.2 * ((φ b.1)⁻¹ * φ b'.1) := by rw [h1]; group
          change φ 1 = (b.2 * (φ b.1)⁻¹)⁻¹ * (b'.2 * (φ b'.1)⁻¹)
          rw [h2, map_one]
          group)) fun k x y => by
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    refine Eq.symm (mk_graph_eq_iff.mpr ⟨k⁻¹, Prod.ext ?_ ?_⟩)
    · change 1 * a.1 * ((k : G) * a.2)⁻¹ = a.1 * (a.2 : G)⁻¹ * (k : G)⁻¹
      group
    · change 1 * b.2 * (φ (k * b.1))⁻¹ = b.2 * (φ b.1)⁻¹ * φ k⁻¹
      rw [map_mul, map_inv]
      group
  invFun := Quotient.lift
    (fun a => Balanced.mk ((a.1, (1 : K)) : (G × K) ⧸ graphSubgroup K (MonoidHom.id K))
      (((1 : K), a.2) : (K × H) ⧸ φ.graph)) fun a b hab => by
    obtain ⟨k, rfl⟩ := mk_graph_eq_iff.mp (Quotient.sound hab)
    refine Balanced.mk_eq_iff.mpr ⟨k⁻¹, ?_, ?_⟩
    · refine mk_graph_eq_iff.mpr ⟨k⁻¹, Prod.ext ?_ ?_⟩
      · change 1 * a.1 = a.1 * k * (k : G)⁻¹
        group
      · change k⁻¹ * 1 = 1 * k⁻¹
        group
    · refine QuotientGroup.eq.mpr (MonoidHom.mem_graph.mpr ?_)
      change φ (1⁻¹ * (k⁻¹ * 1)) = (a.2 * φ k)⁻¹ * (1 * a.2)
      rw [inv_one, one_mul, mul_one, map_inv]
      group
  left_inv z := by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk z
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    refine congrArg₂ Balanced.mk (mk_graph_eq_iff.mpr ⟨a.2, Prod.ext ?_ ?_⟩)
      (QuotientGroup.eq.mpr (MonoidHom.mem_graph.mpr ?_))
    · change a.1 = a.1 * (a.2 : G)⁻¹ * a.2
      group
    · exact (one_mul a.2).symm
    · change φ (1⁻¹ * b.1) = (b.2 * (φ b.1)⁻¹)⁻¹ * b.2
      rw [inv_one, one_mul]
      group
  right_inv z := by
    induction z using QuotientGroup.induction_on with | H a =>
    refine mk_graph_eq_iff.mpr ⟨1, Prod.ext ?_ ?_⟩
    · change a.1 = a.1 * ((1 : K) : G)⁻¹ * ((1 : K) : G)
      simp
    · change a.2 = a.2 * (φ 1)⁻¹ * φ 1
      simp
  map_smul' c z := by
    obtain ⟨x, y, rfl⟩ := Balanced.exists_mk z
    induction x using QuotientGroup.induction_on with | H a =>
    induction y using QuotientGroup.induction_on with | H b =>
    refine mk_graph_eq_iff.mpr ⟨1, Prod.ext ?_ ?_⟩
    · change c.1 * (a.1 * (a.2 : G)⁻¹) = c.1 * a.1 * (((1 : K) * a.2 : K) : G)⁻¹ * ((1 : K) : G)
      simp [mul_assoc]
    · change c.2 * (b.2 * (φ b.1)⁻¹) = c.2 * b.2 * (φ (1 * b.1))⁻¹ * φ 1
      simp [mul_assoc]

end Factorization

section Tensor

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The `G`-set `E ×_H X` for a `(G, H)`-set `E` and an `H`-set `X`. -/
abbrev Tensor (G H E X : Type*) [Group G] [Group H] [MulAction (G × H) E] [MulAction H X] :
    Type _ :=
  ResGSet (MonoidHom.inl G Unit)
    (Balanced (G := G) (K := Unit) H E (ResGSet (MonoidHom.fst H Unit) X))

/-- The class of a pair in the `G`-set `G ×_K φ^* X`. -/
def graphMk (K : Subgroup G) (φ : K →* H) {X : Type*} [MulAction H X] (g : G) (x : X) :
    IndGSet K (ResGSet φ X) := IndGSet.mk g ((ResGSet.toFun φ X).symm x)

lemma graphMk_mul {K : Subgroup G} (φ : K →* H) {X : Type*} [MulAction H X] (g : G) (k : K)
    (x : X) : graphMk K φ (g * k) x = graphMk K φ g (φ k • x) :=
  IndGSet.mk_mul g k _

/-- For the bundle `E = G ×_K H` over `G/K` which belongs to `φ : K → H`, the `G`-set `E ×_H X` is
the `G`-set `G ×_K φ^* X` which is induced from the restriction of `X` along `φ`. -/
def tensorGraph (K : Subgroup G) (φ : K →* H) (X : Type*) [MulAction H X] :
    GSetEquiv G (Tensor G H ((G × H) ⧸ graphSubgroup K φ) X) (IndGSet K (ResGSet φ X)) where
  toFun := Balanced.map (fun e (x : X) =>
      Quotient.lift (fun a : G × H => graphMk K φ a.1 (a.2⁻¹ • x))
        (fun a b hab => by
          obtain ⟨k, rfl⟩ := mk_graph_eq_iff.mp (Quotient.sound hab)
          change _ = graphMk K φ (a.1 * (k : G)) ((a.2 * φ k)⁻¹ • x)
          rw [graphMk_mul, smul_smul]
          congr 2
          group) e) fun h e x => by
    induction e using QuotientGroup.induction_on with | H a =>
    change graphMk K φ (1 * a.1) ((h * a.2)⁻¹ • h • (@id X x)) =
      graphMk K φ a.1 (a.2⁻¹ • (@id X x))
    rw [one_mul, smul_smul]
    congr 2
    group
  invFun := Quotient.lift (fun p : G × ResGSet φ X =>
      Balanced.mk (((p.1, (1 : H)) : G × H) : (G × H) ⧸ graphSubgroup K φ) (p.2 : X))
    fun p q ⟨k, h1, h2⟩ => by
      refine Balanced.mk_eq_iff.mpr ⟨φ k, ?_, h2⟩
      refine mk_graph_eq_iff.mpr ⟨k, Prod.ext ?_ ?_⟩
      · change 1 * p.1 = q.1 * k
        rw [h1]
        group
      · change φ k * 1 = 1 * φ k
        group
  left_inv z := by
    obtain ⟨e, x, rfl⟩ := Balanced.exists_mk z
    induction e using QuotientGroup.induction_on with | H a =>
    refine Balanced.mk_eq_iff.mpr ⟨a.2, ?_, ?_⟩
    · refine mk_graph_eq_iff.mpr ⟨1, Prod.ext ?_ ?_⟩
      · change 1 * a.1 = a.1 * ((1 : K) : G)
        simp
      · change a.2 * 1 = a.2 * φ 1
        simp
    · exact (smul_inv_smul a.2 (@id X x)).symm
  right_inv z := by
    obtain ⟨g, x, rfl⟩ := IndGSet.mk_surjective z
    change graphMk K φ g ((1 : H)⁻¹ • (@id X x)) = graphMk (X := X) K φ g x
    rw [inv_one]
    exact congrArg (graphMk K φ g) (one_smul H (@id X x))
  map_smul' c z := by
    obtain ⟨e, x, rfl⟩ := Balanced.exists_mk
      (z : Balanced (G := G) (K := Unit) H ((G × H) ⧸ graphSubgroup K φ)
        (ResGSet (MonoidHom.fst H Unit) X))
    induction e using QuotientGroup.induction_on with | H a =>
    change graphMk K φ (c * a.1) (((1 : H) * a.2)⁻¹ • (1 : H) • (@id X x)) =
      graphMk K φ (c * a.1) (a.2⁻¹ • (@id X x))
    rw [one_mul]
    exact congrArg (fun y : X => graphMk K φ (c * a.1) (a.2⁻¹ • y)) (one_smul H (@id X x))

variable [Finite G] [Finite H] [Finite K]

lemma res_res {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃] [Finite G₁] [Finite G₂]
    [Finite G₃] (α : G₁ →* G₂) (β : G₂ →* G₃) (x : BurnsideRing G₃) :
    res α (res β x) = res (β.comp α) x :=
  ext_mark fun L => by rw [mark_res, mark_res, mark_res, Subgroup.map_map]

lemma res_id {G₁ : Type*} [Group G₁] [Finite G₁] (x : BurnsideRing G₁) :
    res (MonoidHom.id G₁) x = x :=
  ext_mark fun L => by rw [mark_res, Subgroup.map_id]

/-- An element of `A(G × H)` induces a homomorphism `A(H) → A(G)`, with `[E] : [X] ↦ [E ×_H X]`. -/
def tensorHom : BurnsideRing (G × H) →+ BurnsideRing H →+ BurnsideRing G where
  toFun e := (res (MonoidHom.inl G Unit)).toAddMonoidHom.comp
    ((bisetComp e).comp (res (MonoidHom.fst H Unit)).toAddMonoidHom)
  map_zero' := AddMonoidHom.ext fun x => by simp
  map_add' e e' := AddMonoidHom.ext fun x => by simp

lemma tensorHom_apply (e : BurnsideRing (G × H)) (x : BurnsideRing H) :
    tensorHom e x = res (MonoidHom.inl G Unit) (bisetComp e (res (MonoidHom.fst H Unit) x)) := rfl

/-- The homomorphism which is induced by a `(G, H)`-set `E` is given by `[X] ↦ [E ×_H X]`. -/
theorem tensorHom_classOf (E X : Type*) [MulAction (G × H) E] [Finite E] [MulAction H X]
    [Finite X] : tensorHom (classOf E : BurnsideRing (G × H)) (classOf X) =
      classOf (Tensor G H E X) := by
  rw [tensorHom_apply, res_classOf, bisetComp_classOf, res_classOf]

/-- For the bundle `G ×_K H` over `G/K` which belongs to `φ : K → H` the induced homomorphism
`A(H) → A(G)` is the restriction along `φ` followed by the induction from `K` to `G`. -/
theorem tensorHom_graph (K : Subgroup G) (φ : K →* H) (x : BurnsideRing H) :
    tensorHom (classOf ((G × H) ⧸ graphSubgroup K φ) : BurnsideRing (G × H)) x =
      ind K (res φ x) := by
  have h : tensorHom (classOf ((G × H) ⧸ graphSubgroup K φ) : BurnsideRing (G × H)) =
      (ind K).comp (res φ).toAddMonoidHom := addHom_ext_classOf fun L => by
    rw [tensorHom_classOf, classOf_congr (tensorGraph K φ (H ⧸ L)), AddMonoidHom.comp_apply]
    change _ = ind K (res φ (classOf (H ⧸ L)))
    rw [res_classOf, ind_classOf]
  exact DFunLike.congr_fun h x

/-- The identity morphism induces the identity. -/
theorem tensorHom_one (x : BurnsideRing G) :
    tensorHom (classOf (Translation G) : BurnsideRing (G × G)) x = x := by
  rw [tensorHom_apply, bisetComp_one_left, res_res]
  exact res_id x

/-- Composites of morphisms induce composites, in the opposite order. -/
theorem tensorHom_comp (e : BurnsideRing (G × H)) (f : BurnsideRing (H × K))
    (x : BurnsideRing K) : tensorHom (bisetComp e f) x = tensorHom e (tensorHom f x) := by
  have h : (MonoidHom.inl H Unit).comp (MonoidHom.fst H Unit) = MonoidHom.id (H × Unit) := rfl
  rw [tensorHom_apply, tensorHom_apply, tensorHom_apply, res_res, h, res_id, bisetComp_assoc]

end Tensor

/-- The class of the bundle `G ×_K H` over `G/K` as a morphism from `G` to `H`. -/
def bundleHom {G H : GlobalGroup.{u}} (K : Subgroup G.carrier) (φ : K →* H.carrier) : G ⟶ H :=
  ⟨classOf ((G.carrier × H.carrier) ⧸ graphSubgroup K φ),
    classOf_mem_rightFreePart (rightFree_quotient_iff.mpr ⟨K, φ, rfl⟩)⟩

/-- The induction morphism from `G` to a subgroup `K`: the group `G` with the actions of `G` and `K`
by translation. -/
def inductionHom (G : GlobalGroup.{u}) (K : Subgroup G.carrier) : G ⟶ ⟨K⟩ :=
  bundleHom (H := ⟨K⟩) K (MonoidHom.id K)

lemma graph_eq_graphSubgroup {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    φ.graph = graphSubgroup ⊤ (φ.comp (⊤ : Subgroup G).subtype) := by
  ext a
  rw [MonoidHom.mem_graph, mem_graphSubgroup]
  refine ⟨fun h => ⟨⟨a.1, trivial⟩, rfl, h⟩, ?_⟩
  rintro ⟨k, h1, h2⟩
  rw [← h1]
  exact h2

/-- The restriction morphism of a homomorphism `φ : G → H`: the group `H` with the action of `G` by
left translation along `φ` and the action of `H` by right translation. -/
def restrictionHom {G H : GlobalGroup.{u}} (φ : G.carrier →* H.carrier) : G ⟶ H :=
  ⟨classOf ((G.carrier × H.carrier) ⧸ φ.graph),
    classOf_mem_rightFreePart (rightFree_quotient_iff.mpr ⟨_, _, graph_eq_graphSubgroup φ⟩)⟩

/-- The class of a bundle over a homogeneous space is the composite of an induction morphism and a
restriction morphism. -/
theorem bundleHom_eq_comp {G H : GlobalGroup.{u}} (K : Subgroup G.carrier) (φ : K →* H.carrier) :
    bundleHom K φ = inductionHom G K ≫ restrictionHom (G := ⟨K⟩) φ :=
  Subtype.ext (((bisetComp_classOf _ _).trans (classOf_congr (graphFactorization K φ))).symm)

/-- The Burnside ring as a contravariant additive functor on the global induction category. -/
def globalBurnside : GlobalGroup.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj G := AddCommGrpCat.of (BurnsideRing G.unop.carrier)
  map f := AddCommGrpCat.ofHom (tensorHom f.unop.1)
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => tensorHom_one x)
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
    tensorHom_comp g.unop.1 f.unop.1 x)

instance : globalBurnside.{u}.Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext (map_add tensorHom f.unop.1 g.unop.1)

end TopComb.GlobalMackey
