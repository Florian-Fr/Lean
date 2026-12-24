module

public import TopComb.Mackey.CoefficientSystems.SimplexClasses
public import TopComb.Mackey.CoefficientSystems.SingularRealization
public import TopComb.Mackey.OrdinaryTheory.Uniqueness

/-!
# The filtration of the realization in an ordinary homology theory

* `EquivariantHomologyTheory.subBd`, `exact_sub_left`, `exact_sub_middle`, `exact_sub_right`: the
  exact sequence of three invariant subspaces `C ⊆ B ⊆ A` of a `G`-space;
* `EquivariantHomologyTheory.injective_push_of_discrete`, `subsingleton_of_finite_discrete`: pairs
  of discrete `G`-spaces;
* `EquivariantHomologyTheory.cellClass`: for the filtration `F_k` of the realization of a family
  `W` of singular simplices relative to a family `V`, the isomorphisms
  `E_q(W_n, V_n) ≅ E_{q+n}(F_{n+1}, F_n)`; `subBd_cellClass`: the boundary formula;
* `EquivariantHomologyTheory.exists_lift_cellClass`, `lift_cellClass_unique`: if the groups
  `E_q(W_n, V_n)` vanish for `q ≠ 0`, then the elements of `E_0(W_n, V_n)` with vanishing
  boundary have unique lifts to `E_n(F_{n+1}, F_0)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology
open Convexity (StdSimplex)

namespace TopComb

universe u w w'

variable {G : Type u} [Group G]

open GSpacePair

section SubPairs

variable {Z : Type u} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
  {Z' : Type u} [TopologicalSpace Z'] [MulAction G Z'] [ContinuousConstSMul G Z']

namespace GSpacePair

/-- The map of pairs of invariant subspaces induced by a `G`-map. -/
def subPairMap (f : C(Z, Z')) (hf : ∀ (g : G) z, f (g • z) = g • f z) {B A : SubMulAction G Z}
    {B' A' : SubMulAction G Z'} (hB : ∀ z ∈ B, f z ∈ B') (hA : ∀ z ∈ A, f z ∈ A') :
    subPair B A ⟶ subPair B' A' :=
  ⟨⟨fun z => ⟨f z.1, hB _ z.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g z => Subtype.ext (hf g z.1), fun {z} hz => hA z.1 hz⟩

/-- The inclusion of pairs of invariant subspaces. -/
abbrev subPairIncl {B A B' A' : SubMulAction G Z} (hB : B ≤ B') (hA : A ≤ A') :
    subPair B A ⟶ subPair B' A' :=
  subPairMap (.id Z) (fun _ _ => rfl) (fun _ h => hB h) fun _ h => hA h

/-- The map `(B, A) → (B', C')` induced by a map of pairs `(X, A) → (A', C')`. -/
def innerToSub {P : GSpacePair G} {A C : SubMulAction G Z} (f : P ⟶ subPair A C)
    {B : Set P.carrier} (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) {B' : SubMulAction G Z}
    (h : ∀ x ∈ B, (f.toMap x).1 ∈ B') : P.inner B hB ⟶ subPair B' C :=
  ⟨⟨fun x => ⟨(f.toMap x.1).1, h _ x.2⟩, (continuous_subtype_val.comp
      (f.toMap.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
    fun g x => Subtype.ext (congrArg (Subtype.val (p := (· ∈ A))) (f.map_smul g x.1)),
    fun {_} hx => f.mapsTo hx⟩

/-- The map `(X, B) → (A', B')` induced by a map of pairs `(X, A) → (A', C')`. -/
def replaceToSub {P : GSpacePair G} {A C : SubMulAction G Z} (f : P ⟶ subPair A C)
    {B : Set P.carrier} (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) {B' : SubMulAction G Z}
    (h : ∀ x ∈ B, (f.toMap x).1 ∈ B') : P.replaceSub B hB ⟶ subPair A B' :=
  ⟨f.toMap, f.map_smul, fun {x} hx => h x hx⟩

/-- The pair `(B, C)` as inner pair of the triple `C ⊆ B ⊆ A`. -/
def innerSubIso {A B C : SubMulAction G Z} (hAB : B ≤ A) :
    (subPair A C).inner {x | x.1 ∈ B} (fun g _ hx => B.smul_mem g hx) ≅ subPair B C where
  hom := innerToSub (𝟙 _) _ fun _ hx => hx
  inv := ⟨⟨fun x => ⟨⟨x.1, hAB x.2⟩, x.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩,
    fun _ _ => rfl, fun hx => hx⟩

end GSpacePair

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)

/-- Commutative squares of maps induce commutative squares. -/
theorem push_comm {P Q R S : GSpacePair G} (f : P ⟶ Q) (g : Q ⟶ S) (h : P ⟶ R) (k : R ⟶ S)
    (e : f ≫ g = h ≫ k) (x : (E.h q).obj P) :
    E.push q g (E.push q f x) = E.push q k (E.push q h x) := by
  rw [push_push, push_push, e]

/-- The connecting homomorphism `E_{q+1}(A, B) → E_q(B, C)` of invariant subspaces. -/
def subBd (A B C : SubMulAction G Z) :
    (E.h (q + 1)).obj (subPair A B) →+ (E.h q).obj (subPair B C) :=
  (E.push q (innerToSub (𝟙 (subPair A C)) (fun g _ hx => B.smul_mem g hx) fun _ hx => hx)).comp
    (E.tripleBd q (subPair A C) {x | x.1 ∈ B} fun g _ hx => B.smul_mem g hx)

theorem subBd_push {P : GSpacePair G} {A B' C : SubMulAction G Z} (f : P ⟶ subPair A C)
    {B : Set P.carrier} (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B)
    (h : ∀ x ∈ B, (f.toMap x).1 ∈ B') (x : (E.h (q + 1)).obj (P.replaceSub B hB)) :
    E.subBd q A B' C (E.push (q + 1) (replaceToSub f hB h) x) =
      E.push q (innerToSub f hB h) (E.tripleBd q P B hB x) := by
  refine (congrArg _ (E.tripleBd_push q f hB (fun g _ hx => B'.smul_mem g hx) h x).symm).trans ?_
  exact E.push_push ..

theorem subBd_map (f : C(Z, Z')) (hf : ∀ (g : G) z, f (g • z) = g • f z) {A B C : SubMulAction G Z}
    {A' B' C' : SubMulAction G Z'} (hA : ∀ z ∈ A, f z ∈ A') (hB : ∀ z ∈ B, f z ∈ B')
    (hC : ∀ z ∈ C, f z ∈ C') (x : (E.h (q + 1)).obj (subPair A B)) :
    E.subBd q A' B' C' (E.push (q + 1) (subPairMap f hf hA hB) x) =
      E.push q (subPairMap f hf hB hC) (E.subBd q A B C x) := by
  refine (E.subBd_push q (subPairMap f hf hA hC) (B := {x | x.1 ∈ B})
    (fun g _ hx => B.smul_mem g hx) (fun x hx => hB x.1 hx) x).trans ?_
  exact (E.push_push q (innerToSub (𝟙 (subPair A C)) _ _) (subPairMap f hf hB hC) _).symm

variable {A B C : SubMulAction G Z} (hBC : C ≤ B) (hAB : B ≤ A)

/-- **Exactness** of `E_{q+1}(B, C) → E_{q+1}(A, C) → E_{q+1}(A, B)`. -/
theorem exact_sub_middle : Function.Exact (E.push (q + 1) (subPairIncl hAB (le_refl C)))
    (E.push (q + 1) (subPairIncl (le_refl A) hBC)) := by
  have h := E.exact_triple_middle q (subPair A C) (B := {x | x.1 ∈ B})
    (fun g _ hx => B.smul_mem g hx) fun x hx => hBC hx
  intro z
  refine (h z).trans ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨E.push (q + 1) (innerSubIso hAB).hom y, E.push_push ..⟩
  · rintro ⟨y, rfl⟩
    exact ⟨E.push (q + 1) (innerSubIso hAB).inv y, E.push_push ..⟩

include hAB in
/-- **Exactness** of `E_{q+1}(A, C) → E_{q+1}(A, B) → E_q(B, C)`. -/
theorem exact_sub_right : Function.Exact (E.push (q + 1) (subPairIncl (le_refl A) hBC))
    (E.subBd q A B C) := by
  have h := E.exact_triple_right q (subPair A C) (B := {x | x.1 ∈ B})
    (fun g _ hx => B.smul_mem g hx) fun x hx => hBC hx
  intro z
  refine Iff.trans ?_ (h z)
  constructor
  · intro hz
    have h1 := E.push_inv_hom q (innerSubIso (C := C) hAB) (E.tripleBd q (subPair A C) _ _ z)
    rw [show E.push q (innerSubIso (C := C) hAB).hom (E.tripleBd q (subPair A C) _ _ z) = 0 from hz,
      map_zero] at h1
    exact h1.symm
  · intro hz
    exact (congrArg (E.push q (innerSubIso (C := C) hAB).hom) hz).trans (map_zero _)

include hBC in
/-- **Exactness** of `E_{q+2}(A, B) → E_{q+1}(B, C) → E_{q+1}(A, C)`. -/
theorem exact_sub_left : Function.Exact (E.subBd (q + 1) A B C)
    (E.push (q + 1) (subPairIncl hAB (le_refl C))) := by
  have h := E.exact_triple_left q (subPair A C) (B := {x | x.1 ∈ B})
    (fun g _ hx => B.smul_mem g hx) fun x hx => hBC hx
  have e := E.push_hom_inv (q + 1) (innerSubIso (C := C) hAB)
  intro z
  have h1 := h (E.push (q + 1) (innerSubIso hAB).inv z)
  rw [push_push] at h1
  refine Iff.trans h1 ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (congrArg _ hy).trans (e z)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, (E.push_inv_hom (q + 1) (innerSubIso hAB) _).symm⟩

end EquivariantHomologyTheory

end SubPairs

/-! ### Discrete pairs -/

/-- An injective map of discrete pairs, followed by the passage to the quotient by the complement
of its image, belongs to every class of maps as in `ExcisiveMaps`. -/
theorem ExcisiveMaps.of_discrete {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop}
    (h𝓦 : ExcisiveMaps 𝓦) {P Q : GSpacePair G} [DiscreteTopology P.carrier]
    [DiscreteTopology Q.carrier] (f : P ⟶ Q) (hsub : ∀ x, f.toMap x ∈ Q.sub → x ∈ P.sub)
    (hinj : ∀ x y, x ∉ P.sub → f.toMap x = f.toMap y → x = y)
    (hsurj : ∀ y ∉ Q.sub, ∃ x, f.toMap x = y) : 𝓦 f :=
  h𝓦.of_relativeHomeo f (isClosed_discrete _) (isClosed_discrete _)
    (fun _ _ _ => isClosed_discrete _) hsub hinj hsurj (fun x => x.1) continuous_fst (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) P.sub (isOpen_discrete _) (fun g _ h => P.smul_mem g h)
    subset_rfl (fun _ h _ => h) fun _ h => h

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)

/-- Injective maps of discrete pairs induce injective homomorphisms. -/
theorem injective_push_of_discrete {P Q : GSpacePair G} [DiscreteTopology P.carrier]
    [DiscreteTopology Q.carrier] (f : P ⟶ Q) (hf : Function.Injective f.toMap)
    (hsub : ∀ x, f.toMap x ∈ Q.sub → x ∈ P.sub) : Function.Injective (E.push q f) := by
  let B : Set Q.carrier := Q.sub ∪ (range f.toMap)ᶜ
  have hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B := by
    rintro g x (hx | hx)
    · exact .inl (Q.smul_mem g hx)
    · refine .inr fun ⟨y, hy⟩ => hx ⟨g⁻¹ • y, ?_⟩
      rw [f.map_smul, hy, inv_smul_smul]
  have : DiscreteTopology (Q.replaceSub B hB).carrier := ‹DiscreteTopology Q.carrier›
  have h : Function.Bijective (E.push q (f ≫ Q.toReplaceSub B hB subset_union_left)) := by
    refine E.excisiveMaps.of_discrete (f ≫ Q.toReplaceSub B hB subset_union_left)
      (fun x hx => ?_) (fun x y _ h => hf h) (fun y hy => ?_) q
    · exact hsub x ((hx : f.toMap x ∈ B).resolve_right fun h => h ⟨x, rfl⟩)
    · by_contra h
      exact hy (.inr h)
  intro x y hxy
  refine h.1 ?_
  rw [← push_push, ← push_push, hxy]

/-- An orbit of a discrete `G`-space as a homogeneous space. -/
def orbitDiscreteIso (Y : Type u) [MulAction G Y] (y : Y) :
    (discrete (G ⧸ MulAction.stabilizer G y) : GSpacePair G) ≅
      discrete (MulAction.orbit G y) :=
  isoOfDiscrete (MulAction.orbitEquivQuotientStabilizer G y).symm (fun g x => by
    induction x using QuotientGroup.induction_on with
    | H h => exact Subtype.ext (mul_smul g h y)) fun _ => Iff.rfl

/-- **The dimension axiom for finite `G`-sets.** -/
theorem subsingleton_discrete_of_finite (hE : E.IsOrdinary) (hq : q ≠ 0) (n : ℕ) :
    ∀ (Y : Type u) [MulAction G Y] [Finite Y], Nat.card Y = n →
      Subsingleton ((E.h q).obj (discrete Y)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y _ _ hn
    rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
    · exact E.subsingleton_h_of_sub_eq_univ q (P := discrete (G := G) Y)
        (eq_univ_of_forall fun x => (hY.false x).elim)
    · let P : GSpacePair G := (discrete (G := G) Y).replaceSub (MulAction.orbit G y) fun g x hx =>
        MulAction.mem_orbit_of_mem_orbit g hx
      have : DiscreteTopology P.carrier :=
        inferInstanceAs (DiscreteTopology (discrete (G := G) Y).carrier)
      let Y' := {x : Y // x ∉ MulAction.orbit G y}
      let _ : MulAction G Y' :=
        { smul := fun g x => ⟨g • x.1, fun h => x.2 (by
            simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h)⟩
          one_smul := fun x => Subtype.ext (one_smul G x.1)
          mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
      have hc : Nat.card Y' < n := by
        rw [← hn]
        exact Finite.card_subtype_lt (x := y) fun h => h (MulAction.mem_orbit_self y)
      have h1 := ih _ hc Y' rfl
      have h2 := hE q (MulAction.stabilizer G y) hq
      let ι : (discrete Y' : GSpacePair G) ⟶ P :=
        ⟨⟨Subtype.val, continuous_of_discreteTopology⟩, fun _ _ => rfl, fun h => h.elim⟩
      have h3 : Function.Bijective (E.push q ι) := E.excisiveMaps.of_discrete ι
        (fun x hx => absurd hx x.2) (fun _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) q
      have : DiscreteTopology ((absSub G).obj P).carrier :=
        inferInstanceAs (DiscreteTopology (MulAction.orbit G y : Set (discrete (G := G) Y).carrier))
      let κ : (discrete (MulAction.orbit G y) : GSpacePair G) ≅ (absSub G).obj P :=
        isoOfDiscrete (Equiv.refl _) (fun _ _ => rfl) fun _ => Iff.rfl
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨z, hz⟩ := (E.ex_space q P x).1 (by
        obtain ⟨z, hz⟩ := h3.2 (E.toPair q P x)
        rw [← hz, Subsingleton.elim z 0, map_zero])
      have h4 : z = 0 := by
        rw [← E.push_hom_inv q (orbitDiscreteIso Y y ≪≫ κ) z,
          Subsingleton.elim (E.push q (orbitDiscreteIso Y y ≪≫ κ).inv z) 0, map_zero]
      exact hz.symm.trans ((congrArg _ h4).trans (map_zero _))

/-- **The dimension axiom for pairs of finite `G`-sets.** -/
theorem subsingleton_of_finite_discrete (hE : E.IsOrdinary) (hq : q ≠ 0) (P : GSpacePair G)
    [DiscreteTopology P.carrier] [Finite P.carrier] : Subsingleton ((E.h q).obj P) := by
  let Y := {x : P.carrier // x ∉ P.sub}
  let _ : MulAction G Y :=
    { smul := fun g x => ⟨g • x.1, fun h => x.2 (by simpa using P.smul_mem g⁻¹ h)⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  let ι : (discrete Y : GSpacePair G) ⟶ P :=
    ⟨⟨Subtype.val, continuous_of_discreteTopology⟩, fun _ _ => rfl, fun h => h.elim⟩
  have h3 : Function.Bijective (E.push q ι) := E.excisiveMaps.of_discrete ι
    (fun x hx => absurd hx x.2) (fun _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hx⟩, rfl⟩) q
  have := E.subsingleton_discrete_of_finite q hE hq _ Y rfl
  exact h3.2.subsingleton

end EquivariantHomologyTheory

/-! ### The filtration by dimension -/

theorem simplexDegree_ne {j m : ℕ} (hj : j < m) : simplexDegree 0 m ≠ simplexDegree 0 j := by
  rw [simplexDegree_eq, simplexDegree_eq]
  lia

namespace SimplexFamily

open SingularRealization

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  (W V : SimplexFamily G X) (W' V' : SimplexFamily G Y)

/-- The subspace `F_k` of the realization: the union of the simplices of `W` which have dimension
`< k` or belong to `V`. -/
abbrev level (k : ℕ) : SubMulAction G (SingularRealization X) := (W.filtration V k).realization

/-- The faces of the simplices of a family. -/
def simplexSetFace (n : ℕ) (j : Fin (n + 2)) : W.simplexSet V (n + 1) ⟶ W.simplexSet V n :=
  ⟨⟨fun σ => ⟨simplexRestrict σ.1 (Fin.succAboveOrderEmb j), W.restrict_mem _ σ.2⟩,
    continuous_of_discreteTopology⟩, fun _ _ => rfl, fun {_} h => V.restrict_mem _ h⟩

variable {W V W' V'}

/-- The map of simplices induced by a `G`-map which maps the family `W` to `W'` and the simplices
of `W` in `V` to `V'`. -/
def simplexSetMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hW : ∀ n, ∀ σ ∈ W.simplices n, f.comp σ ∈ W'.simplices n)
    (hV : ∀ n, ∀ σ ∈ V.simplices n, f.comp σ ∈ V'.simplices n) (n : ℕ) :
    W.simplexSet V n ⟶ W'.simplexSet V' n :=
  ⟨⟨fun σ => ⟨f.comp σ.1, hW n _ σ.2⟩, continuous_of_discreteTopology⟩,
    fun g σ => Subtype.ext (ContinuousMap.ext fun t => hf g (σ.1 t)), fun {_} h => hV n _ h⟩

theorem map_smul (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (g : G) (x) :
    SingularRealization.map f (g • x) = g • SingularRealization.map f x :=
  SingularRealization.ind (p := fun x =>
    SingularRealization.map f (g • x) = g • SingularRealization.map f x)
    (fun _ σ t => congrArg (SingularRealization.mk · t) (ContinuousMap.ext fun s => hf g (σ s))) x

theorem map_mem_level (f : C(X, Y)) (hW : ∀ n, ∀ σ ∈ W.simplices n, f.comp σ ∈ W'.simplices n)
    (hV : ∀ n, ∀ σ ∈ V.simplices n, f.comp σ ∈ V'.simplices n) {k k' : ℕ} (hk : k ≤ k') :
    ∀ x ∈ W.level V k, SingularRealization.map f x ∈ W'.level V' k' := by
  rintro _ ⟨j, τ, u, hτ, rfl⟩
  exact mk_mem (mem_filtration (hW _ _ hτ.1) (hτ.2.imp (fun h => h.trans_le hk) (hV _ _))) u

end SimplexFamily

namespace EquivariantHomologyTheory

open SingularRealization SimplexFamily

variable (E : EquivariantHomologyTheory.{u, w} G) (q : ℤ)
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  (W V : SimplexFamily G X) {W' V' : SimplexFamily G Y}

/-- **The isomorphisms** `E_q(W_n, V_n) ≅ E_{q+n}(F_{n+1}, F_n)`. -/
def cellClass (n : ℕ) : (E.h q).obj (W.simplexSet V n) ≃+
    (E.h (simplexDegree q n)).obj (subPair (W.level V (n + 1)) (W.level V n)) :=
  (E.simplexClass q (W.simplexSet V n) n).trans
    (AddEquiv.ofBijective _ (E.excisiveMaps.characteristicMap W V n (simplexDegree q n)))

/-- The boundary `E_q(W_{n+1}, V_{n+1}) → E_q(W_n, V_n)`, the alternating sum of the faces. -/
def simplexSetBd (n : ℕ) :
    (E.h q).obj (W.simplexSet V (n + 1)) →+ (E.h q).obj (W.simplexSet V n) :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.push q (W.simplexSetFace V n j)

theorem simplexSetBd_apply (n : ℕ) (m : (E.h q).obj (W.simplexSet V (n + 1))) :
    E.simplexSetBd q W V n m =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • E.push q (W.simplexSetFace V n j) m := by
  rw [simplexSetBd, AddMonoidHom.finsetSum_apply]
  rfl

/-- **The boundary formula** for the classes of the cells. -/
theorem subBd_cellClass (n : ℕ) (m : (E.h q).obj (W.simplexSet V (n + 1))) :
    E.subBd (simplexDegree q n) _ _ (W.level V n) (E.cellClass q W V (n + 1) m) =
      E.cellClass q W V n (E.simplexSetBd q W V n m) := by
  let S := W.simplexSet V (n + 1)
  have hF : ∀ x ∈ (simplexPair S (simplexFaces ∅)).sub,
      SingularRealization.mk x.1.1 x.2 ∈ W.level V n := by
    rintro ⟨σ, t⟩ (h | ⟨i, h, -⟩ | ⟨i, j, hij, hi, hj⟩)
    · exact mk_mem (mem_filtration σ.2 (.inr h)) t
    · exact absurd h (notMem_empty i)
    · obtain ⟨j', θ, v, hv, rfl⟩ := exists_interior_face t
      refine mk_mem_iff.2 ⟨j', θ, v, mem_filtration (W.restrict_mem θ σ.2) (.inl ?_), rfl⟩
      have h1 : ∀ a, θ a ≠ i ∧ θ a ≠ j := fun a => by
        constructor <;> rintro rfl <;> refine hv (mem_simplexBoundary.2 ⟨a, ?_⟩)
        · rwa [weights_map_of_injective θ.injective] at hi
        · rwa [weights_map_of_injective θ.injective] at hj
      have h2 : (Finset.univ.map θ.toEmbedding).card ≤ (({i, j} : Finset (Fin (n + 2)))ᶜ).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
          simpa using h1 a
      rw [Finset.card_map, Finset.card_compl, Finset.card_pair hij] at h2
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      lia
  let f : simplexPair S (simplexFaces ∅) ⟶ subPair (W.level V (n + 2)) (W.level V n) :=
    ⟨(W.characteristicMap V (n + 1)).toMap, (W.characteristicMap V (n + 1)).map_smul,
      fun {x} hx => hF x hx⟩
  have h0 := E.subBd_push (simplexDegree q n) f (B' := W.level V (n + 1))
    (simplexPair_smul_mem S (simplexBoundary (n + 1)))
    (fun x hx => (W.characteristicMap V (n + 1)).mapsTo hx) (E.simplexClass q S (n + 1) m)
  refine h0.trans ((congrArg _ (E.simplexBd_simplexSusp _ S (E.simplexClass q S n m))).trans ?_)
  rw [simplexSetBd_apply, map_sum]
  refine (map_sum (E.push (simplexDegree q n) _) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_zsmul]
  refine (map_zsmul (E.push (simplexDegree q n) _) _ _).trans (congrArg _ ?_)
  have h1 := E.push_simplexClass q (W.simplexSetFace V n j) n m
  refine Eq.trans ?_ (congrArg (E.push _ (W.characteristicMap V n)) h1)
  have h2 : facePairMap S ∅ univ j trivial ≫ innerToSub f
      (simplexPair_smul_mem S (simplexBoundary (n + 1)))
      (fun x hx => (W.characteristicMap V (n + 1)).mapsTo hx) =
      simplexPairMap (W.simplexSetFace V n j) (.id _) (mapsTo_id _) ≫ W.characteristicMap V n :=
    hom_ext fun x => Subtype.ext (mk_map x.1.1 (Fin.succAboveOrderEmb j) x.2)
  exact E.push_comm (simplexDegree q n) _ _ _ _ h2 _

variable {W V}

/-- The classes of the cells are natural. -/
theorem push_cellClass (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hW : ∀ n, ∀ σ ∈ W.simplices n, f.comp σ ∈ W'.simplices n)
    (hV : ∀ n, ∀ σ ∈ V.simplices n, f.comp σ ∈ V'.simplices n) (n : ℕ)
    (m : (E.h q).obj (W.simplexSet V n)) :
    E.push _ (subPairMap (SingularRealization.map f) (map_smul f hf)
        (map_mem_level f hW hV le_rfl) (map_mem_level f hW hV le_rfl)) (E.cellClass q W V n m) =
      E.cellClass q W' V' n (E.push q (simplexSetMap f hf hW hV n) m) := by
  have h1 := E.push_simplexClass q (simplexSetMap f hf hW hV n) n m
  refine Eq.trans ?_ (congrArg (E.push _ (W'.characteristicMap V' n)) h1)
  exact E.push_comm (simplexDegree q n) (W.characteristicMap V n) _
    (simplexPairMap (simplexSetMap f hf hW hV n) (.id _) (mapsTo_id _)) _ rfl _

theorem push_simplexSetBd (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hW : ∀ n, ∀ σ ∈ W.simplices n, f.comp σ ∈ W'.simplices n)
    (hV : ∀ n, ∀ σ ∈ V.simplices n, f.comp σ ∈ V'.simplices n) (n : ℕ)
    (m : (E.h q).obj (W.simplexSet V (n + 1))) :
    E.push q (simplexSetMap f hf hW hV n) (E.simplexSetBd q W V n m) =
      E.simplexSetBd q W' V' n (E.push q (simplexSetMap f hf hW hV (n + 1)) m) := by
  rw [simplexSetBd_apply, simplexSetBd_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, push_push, push_push]
  rfl

variable (W V)

/-- The families whose groups `E_q(W_n, V_n)` vanish for `q ≠ 0`. -/
def IsConcentrated : Prop :=
  ∀ (n : ℕ) (q : ℤ), q ≠ 0 → Subsingleton ((E.h q).obj (W.simplexSet V n))

/-- The elements of `E_0(W_n, V_n)` with vanishing boundary. -/
def IsSimplexCycle : ∀ n : ℕ, (E.h 0).obj (W.simplexSet V n) → Prop
  | 0, _ => True
  | n + 1, m => E.simplexSetBd 0 W V n m = 0

variable {W V} (hWV : E.IsConcentrated W V)

include hWV

theorem subsingleton_cell (n : ℕ) (hq : q ≠ simplexDegree 0 n) :
    Subsingleton ((E.h q).obj (subPair (W.level V (n + 1)) (W.level V n))) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = simplexDegree r n :=
    ⟨q - n, by rw [simplexDegree_eq, sub_add_cancel]⟩
  have := hWV n r fun h => hq (h ▸ rfl)
  exact (E.cellClass r W V n).symm.toEquiv.subsingleton

/-- `E_q(F_m, F_0) = 0`, unless `q` is one of the numbers `0, …, m - 1`. -/
theorem subsingleton_level (m : ℕ) : ∀ q : ℤ, (∀ j < m, q ≠ simplexDegree 0 j) →
    Subsingleton ((E.h q).obj (subPair (W.level V m) (W.level V 0))) := by
  induction m with
  | zero =>
    exact fun q _ => E.subsingleton_h_of_sub_eq_univ q (eq_univ_of_forall fun x => x.2)
  | succ m ih =>
    intro q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, (sub_add_cancel q 1).symm⟩
    have h1 := ih (r + 1) fun j hj => hq j (hj.trans m.lt_succ_self)
    have h2 := E.subsingleton_cell (r + 1) hWV m (hq m m.lt_succ_self)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (E.exact_sub_middle r (W.filtration_mono V m.zero_le)
      (W.filtration_mono V m.le_succ) x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

/-- An element of `E_n(F_{n+1}, F_0)` is determined by its image in `E_n(F_{n+1}, F_n)`. -/
theorem lift_cellClass_unique (n : ℕ) : Function.Injective (E.push (simplexDegree 0 n)
    (subPairIncl (le_refl (W.level V (n + 1))) (W.filtration_mono V n.zero_le))) := by
  have h1 := E.subsingleton_level hWV n (simplexDegree 0 n) fun j hj => simplexDegree_ne hj
  revert h1
  obtain ⟨r, hr⟩ : ∃ r, simplexDegree 0 n = r + 1 := ⟨simplexDegree 0 n - 1, by lia⟩
  rw [hr]
  intro h1
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (E.exact_sub_middle r (W.filtration_mono V n.zero_le)
    (W.filtration_mono V n.le_succ) x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

/-- **Lifting of cycles**: the class of a cycle comes from `E_n(F_{n+1}, F_0)`. -/
theorem exists_lift_cellClass (n : ℕ) (m : (E.h 0).obj (W.simplexSet V n))
    (hm : E.IsSimplexCycle W V n m) :
    ∃ x, E.push (simplexDegree 0 n) (subPairIncl (le_refl (W.level V (n + 1)))
      (W.filtration_mono V n.zero_le)) x = E.cellClass 0 W V n m := by
  cases n with
  | zero => exact ⟨_, E.push_id _ _⟩
  | succ n =>
    refine (E.exact_sub_right (simplexDegree 0 n) (W.filtration_mono V (n + 1).zero_le)
      (W.filtration_mono V (n + 1).le_succ) _).1 ?_
    refine E.lift_cellClass_unique hWV n ?_
    rw [map_zero]
    refine (E.subBd_map (simplexDegree 0 n) (.id _) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ h => W.filtration_mono V n.zero_le h) _).symm.trans ?_
    refine (congrArg _ (E.push_id _ _)).trans ((E.subBd_cellClass 0 W V n m).trans ?_)
    rw [show E.simplexSetBd 0 W V n m = 0 from hm, map_zero]

/-- The lift of a boundary vanishes in `E_n(F_{n+2}, F_0)`. -/
theorem push_lift_of_boundary (n : ℕ) (m : (E.h 0).obj (W.simplexSet V (n + 1)))
    (x : (E.h (simplexDegree 0 n)).obj (subPair (W.level V (n + 1)) (W.level V 0)))
    (hx : E.push (simplexDegree 0 n) (subPairIncl (le_refl _) (W.filtration_mono V n.zero_le)) x =
      E.cellClass 0 W V n (E.simplexSetBd 0 W V n m)) :
    E.push (simplexDegree 0 n) (subPairIncl (W.filtration_mono V (n + 1).le_succ) (le_refl _)) x =
      0 := by
  have h : E.subBd (simplexDegree 0 n) _ _ (W.level V 0) (E.cellClass 0 W V (n + 1) m) = x := by
    refine E.lift_cellClass_unique hWV n ?_
    rw [hx, ← subBd_cellClass]
    refine (E.subBd_map (simplexDegree 0 n) (.id _) (fun _ _ => rfl) (fun _ h => h) (fun _ h => h)
      (fun _ h => W.filtration_mono V n.zero_le h) _).symm.trans ?_
    exact congrArg _ (E.push_id _ _)
  rw [← h]
  generalize E.cellClass 0 W V (n + 1) m = y
  revert y
  change ∀ y : (E.h (simplexDegree 0 n + 1)).obj _, _
  generalize simplexDegree 0 n = r
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  intro y
  exact (E.exact_sub_left r (W.filtration_mono V (n + 1).zero_le)
    (W.filtration_mono V (n + 1).le_succ) _).2 ⟨y, rfl⟩

end EquivariantHomologyTheory

end TopComb
