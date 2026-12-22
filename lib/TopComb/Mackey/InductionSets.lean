module

public import TopComb.Mackey.SpanAction
public import TopComb.Mackey.Green

/-!
# Induction sets and the defect set of a Green functor

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV §9, pp. 279–282, for a finite group
`G`, with Mackey and Green functors on finite `G`-sets (`Action FintypeCat G`) and `G/G` a
terminal object `P`.

* `FinGSet.quotObj G H`: the homogeneous space `G/H` as an object; `FinGSet.quotientHomOfConj`:
  the `G`-map `G/L → G/L'`, `aL ↦ a g⁻¹ L'`, for `g L g⁻¹ ≤ L'`.
* `MackeyFunctor.systemInduction hP H`, `MackeyFunctor.systemRestriction hP H`: the maps
  `p(Σ)`, `i(Σ)` of (9.1), (9.2) for an induction system `Σ = (G/H_j | j ∈ J)`; projective and
  injective systems (`IsProjectiveSystem`, `IsInjectiveSystem`).
* `MackeyFunctor.inductionMap hP E : ⊕_{(H) ∈ E} M(G/H) → M(G/G)` for a finite set `E` of
  conjugacy classes, `(x_(H)) ↦ Σ p(H)_* x_(H)`; `E` is an **induction set**
  (`MackeyFunctor.IsInductionSet`) if it is onto (tom Dieck p. 281).
* The image grows with the order `E ≤ F` (`InductionLE`: each `(H) ∈ E` is subconjugate to some
  `(K) ∈ F`; `range_inductionMap_mono`), and the push-forward to `G/G` from any finite `G`-set
  `X` lands in the image of every `E` bounding the isotropy groups of `X`
  (`range_push_le_range_inductionMap`, through the action of spans).
* For a Green functor `U` the image is a right ideal (`GreenFunctor.mul_mem_range_inductionMap`);
  two induction sets have a common lower bound (`GreenFunctor.isInductionSet_refine`), so there
  is an induction set below all others, and exactly one antichain among them: **the defect set**
  (`GreenFunctor.existsUnique_defectSet`, tom Dieck IV (9.6)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb

universe u v

variable {G : Type u} [Group G]

namespace FinGSet

variable (G) in
/-- The homogeneous space `G/H` as an object of `Action FintypeCat G`. -/
abbrev quotObj [Finite G] (H : Subgroup G) : Action FintypeCat.{u} G :=
  finObj G (G ⧸ H)

/-- The `G`-map `G/L → G/L'`, `aL ↦ a g⁻¹ L'`, for `g L g⁻¹ ≤ L'`. -/
def quotientHomOfConj {L L' : Subgroup G} (g : G) (h : MulAut.conj g • L ≤ L') :
    G ⧸ L →[G] G ⧸ L' where
  toFun := Quotient.lift (fun a : G => ((a * g⁻¹ : G) : G ⧸ L')) fun a b hab => by
    have h1 : a⁻¹ * b ∈ L := QuotientGroup.leftRel_apply.mp hab
    have h2 : g * (a⁻¹ * b) * g⁻¹ ∈ L' := h (by
      rw [TopComb.mem_conj_smul_iff]
      simpa [mul_assoc] using h1)
    apply QuotientGroup.eq.mpr
    simpa [mul_assoc, mul_inv_rev] using h2
  map_smul' c q := by
    induction q using QuotientGroup.induction_on with | H a => ?_
    change (((c * a) * g⁻¹ : G) : G ⧸ L') = (((c * (a * g⁻¹)) : G) : G ⧸ L')
    rw [mul_assoc]

end FinGSet

open FinGSet BurnsideOver BurnsideCat

/-- The order on finite sets of conjugacy classes used for induction sets (tom Dieck p. 281):
`E ≤ F` if each `(H) ∈ E` is subconjugate to some `(K) ∈ F`. -/
def InductionLE (E F : Finset (OrbitType G)) : Prop :=
  ∀ o ∈ E, ∃ o' ∈ F, o ≤ o'

lemma InductionLE.refl (E : Finset (OrbitType G)) : InductionLE E E :=
  fun o ho => ⟨o, ho, le_rfl⟩

lemma InductionLE.trans {E F F' : Finset (OrbitType G)} (h : InductionLE E F)
    (h' : InductionLE F F') : InductionLE E F' := fun o ho => by
  obtain ⟨o', ho', hle⟩ := h o ho
  obtain ⟨o'', ho'', hle'⟩ := h' o' ho'
  exact ⟨o'', ho'', hle.trans hle'⟩

namespace MackeyFunctor

variable [Finite G] (M : MackeyFunctor.{u, v, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- **The induction map** (tom Dieck IV (9.1), p. 281) of a finite set `E` of conjugacy classes:
`⊕_{(H) ∈ E} M(G/H) → M(G/G)`, `(x_(H)) ↦ Σ p(H)_* x_(H)`, `H` the chosen representative. -/
def inductionMap (E : Finset (OrbitType G)) :
    (∀ o : OrbitType G, M.obj (quotObj G o.out)) →+ M.obj P :=
  ∑ o ∈ E, (M.push (hP.from (quotObj G o.out))).comp
    (Pi.evalAddMonoidHom (fun o : OrbitType G => M.obj (quotObj G o.out)) o)

lemma inductionMap_apply (E : Finset (OrbitType G))
    (x : ∀ o : OrbitType G, M.obj (quotObj G o.out)) :
    M.inductionMap hP E x = ∑ o ∈ E, M.push (hP.from (quotObj G o.out)) (x o) := by
  rw [inductionMap, AddMonoidHom.finsetSum_apply]
  rfl

/-- `E` is an **induction set** for `M` if the induction map of `E` is onto. -/
def IsInductionSet (E : Finset (OrbitType G)) : Prop :=
  Function.Surjective (M.inductionMap hP E)

/-- **The induction map of an induction system** (tom Dieck IV (9.1), p. 279): for a finite
family `Σ = (G/H_j | j ∈ J)`, `p(Σ) : ⊕_j M(G/H_j) → M(G/G)`, `(x_j) ↦ Σ_j p(H_j)_* x_j`. -/
def systemInduction {J : Type*} [Fintype J] (H : J → Subgroup G) :
    (∀ j, M.obj (quotObj G (H j))) →+ M.obj P :=
  ∑ j, (M.push (hP.from (quotObj G (H j)))).comp
    (Pi.evalAddMonoidHom (fun j => M.obj (quotObj G (H j))) j)

lemma systemInduction_apply {J : Type*} [Fintype J] (H : J → Subgroup G)
    (x : ∀ j, M.obj (quotObj G (H j))) :
    M.systemInduction hP H x = ∑ j, M.push (hP.from (quotObj G (H j))) (x j) := by
  rw [systemInduction, AddMonoidHom.finsetSum_apply]
  rfl

/-- **The restriction map of an induction system** (tom Dieck IV (9.2), p. 279):
`i(Σ) : M(G/G) → ⊕_j M(G/H_j)`, `x ↦ (p(H_j)^* x)_j`. -/
def systemRestriction {J : Type*} (H : J → Subgroup G) :
    M.obj P →+ ∀ j, M.obj (quotObj G (H j)) :=
  AddMonoidHom.pi fun j => M.pull (hP.from (quotObj G (H j)))

lemma systemRestriction_apply {J : Type*} (H : J → Subgroup G) (x : M.obj P) (j : J) :
    M.systemRestriction hP H x j = M.pull (hP.from (quotObj G (H j))) x := rfl

/-- An induction system is **projective** for `M` if `p(Σ)` is onto (tom Dieck p. 279). -/
def IsProjectiveSystem {J : Type*} [Fintype J] (H : J → Subgroup G) : Prop :=
  Function.Surjective (M.systemInduction hP H)

/-- An induction system is **injective** for `M` if `i(Σ)` is one-to-one (tom Dieck p. 279). -/
def IsInjectiveSystem {J : Type*} (H : J → Subgroup G) : Prop :=
  Function.Injective (M.systemRestriction hP H)

lemma push_mem_range_inductionMap {E : Finset (OrbitType G)} {o : OrbitType G} (ho : o ∈ E)
    (z : M.obj (quotObj G o.out)) :
    M.push (hP.from (quotObj G o.out)) z ∈ (M.inductionMap hP E).range := by
  classical
  refine ⟨Pi.single o z, ?_⟩
  rw [inductionMap_apply, Finset.sum_eq_single_of_mem o ho fun o' _ ho' => ?_, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne ho', map_zero]

/-- Push-forwards to `G/G` from a smaller orbit have smaller image: if `(L) ≤ (K)` then
`p(L)_* M(G/L) ⊆ p(K)_* M(G/K)`. -/
lemma push_mem_range_push_of_le {L K : Subgroup G} (h : OrbitType.mk L ≤ OrbitType.mk K)
    (z : M.obj (quotObj G L)) :
    M.push (hP.from (quotObj G L)) z ∈ (M.push (hP.from (quotObj G K))).range := by
  obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.mp h
  let φ : quotObj G L ⟶ quotObj G K := homOf (quotientHomOfConj g hg)
  refine ⟨M.push φ z, ?_⟩
  rw [← push_comp_apply, hP.hom_ext (φ ≫ hP.from _) (hP.from _)]

lemma push_mem_range_inductionMap_of_le {E : Finset (OrbitType G)} {L : Subgroup G}
    {o : OrbitType G} (ho : o ∈ E) (h : OrbitType.mk L ≤ o) (z : M.obj (quotObj G L)) :
    M.push (hP.from (quotObj G L)) z ∈ (M.inductionMap hP E).range := by
  obtain ⟨z', hz'⟩ := M.push_mem_range_push_of_le hP (K := o.out) (by rwa [OrbitType.mk_out]) z
  rw [← hz']
  exact M.push_mem_range_inductionMap hP ho z'

/-- The image of induction grows with the order of induction sets. -/
theorem range_inductionMap_mono {E F : Finset (OrbitType G)} (h : InductionLE E F) :
    (M.inductionMap hP E).range ≤ (M.inductionMap hP F).range := by
  rintro _ ⟨x, rfl⟩
  rw [inductionMap_apply]
  refine AddSubgroup.sum_mem _ fun o ho => ?_
  obtain ⟨o', ho', hle⟩ := h o ho
  exact M.push_mem_range_inductionMap_of_le hP ho' (by rwa [OrbitType.mk_out]) _

/-- **Push-forward from a `G`-set with bounded isotropy**: if every isotropy group of `X` is
subconjugate to a member of `E`, then `X → G/G` pushes `M(X)` into the image of induction from
`E`. (The class of `G/G ← X = X` acts as `Σ_α n_α α(1)_* α(2)^*` with `α : G/L_α → G/G × X`,
`L_α` fixing a point of `X`.) -/
theorem range_push_le_range_inductionMap {E : Finset (OrbitType G)} {X : Action FintypeCat.{u} G}
    (hX : ∀ x : X.V, ∃ o ∈ E, OrbitType.mk (stabilizer G x) ≤ o) :
    (M.push (hP.from X)).range ≤ (M.inductionMap hP E).range := by
  rintro _ ⟨m, rfl⟩
  have h := DFunLike.congr_fun (M.spanAct_classOver X (hP.from X) (𝟙 X)) m
  rw [M.pull_id, AddMonoidHom.comp_id, M.spanAct_eq_sum, AddMonoidHom.finsetSum_apply] at h
  rw [← h]
  refine AddSubgroup.sum_mem _ fun α _ => AddSubgroup.zsmul_mem _ ?_ _
  rw [AddMonoidHom.comp_apply, hP.hom_ext (repFst α) (hP.from _)]
  obtain ⟨o, ho, hle⟩ := hX α.out.pt.2
  have hfix : α.out.sub ≤ stabilizer G α.out.pt.2 := fun g hg =>
    congrArg Prod.snd (α.out.smul_pt g hg)
  exact M.push_mem_range_inductionMap_of_le hP (L := α.out.sub) ho
    ((OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hfix⟩).trans hle) _

end MackeyFunctor

namespace GreenFunctor

variable [Finite G] (U : GreenFunctor.{u, v, u} G) {P : Action FintypeCat.{u} G}
  (hP : IsTerminal P)

/-- The image of induction is a right ideal: `p_*(x) · u = p_*(x · p^* u)`. -/
theorem mul_mem_range_inductionMap {E : Finset (OrbitType G)} {m : U.obj P}
    (hm : m ∈ (U.inductionMap hP E).range) (w : U.obj P) :
    U.pairing.mul P m w ∈ (U.inductionMap hP E).range := by
  obtain ⟨x, rfl⟩ := hm
  rw [MackeyFunctor.inductionMap_apply, map_sum, AddMonoidHom.finsetSum_apply]
  refine AddSubgroup.sum_mem _ fun o ho => ?_
  rw [U.pairing.push_mul]
  exact U.toMackeyFunctor.push_mem_range_inductionMap hP ho _

/-- An induction set of a Green functor is one whose image contains `1`. -/
theorem isInductionSet_iff_one_mem {E : Finset (OrbitType G)} :
    U.IsInductionSet hP E ↔ U.one P ∈ (U.inductionMap hP E).range := by
  refine ⟨fun h => h _, fun h w => ?_⟩
  have := U.mul_mem_range_inductionMap hP h w
  rwa [U.one_mul] at this

/-- The set `{(H)} = {(G)}` is an induction set: `G/G → G/G` has a section. -/
theorem isInductionSet_top : U.IsInductionSet hP {OrbitType.mk ⊤} := by
  have hout : (OrbitType.mk (⊤ : Subgroup G)).out = ⊤ := by
    obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk (⊤ : Subgroup G)))
    rw [eq_top_iff]
    intro x _
    have hx : g * x * g⁻¹ ∈ MulAut.conj g • (OrbitType.mk (⊤ : Subgroup G)).out := by
      rw [hg]
      exact Subgroup.mem_top _
    rw [TopComb.mem_conj_smul_iff] at hx
    have hgx : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rwa [hgx] at hx
  let s : P ⟶ quotObj G (OrbitType.mk (⊤ : Subgroup G)).out :=
    homOf ⟨fun _ => ((1 : G) : G ⧸ (OrbitType.mk (⊤ : Subgroup G)).out), fun g _ => by
      change ((1 : G) : G ⧸ (OrbitType.mk (⊤ : Subgroup G)).out) =
        ((g * 1 : G) : G ⧸ (OrbitType.mk (⊤ : Subgroup G)).out)
      exact QuotientGroup.eq.mpr (by rw [hout]; exact Subgroup.mem_top _)⟩
  refine (U.isInductionSet_iff_one_mem hP).mpr ?_
  have := U.toMackeyFunctor.push_mem_range_inductionMap hP (Finset.mem_singleton_self _)
    (U.push s (U.one P))
  rwa [← MackeyFunctor.push_comp_apply, hP.hom_ext (s ≫ hP.from _) (𝟙 P),
    MackeyFunctor.push_id_apply] at this

/-- The common refinement of two sets of conjugacy classes: the classes below a member of each. -/
def refine (E F : Finset (OrbitType G)) : Finset (OrbitType G) :=
  haveI := Classical.decPred fun o : OrbitType G => (∃ e ∈ E, o ≤ e) ∧ ∃ f ∈ F, o ≤ f
  Finset.univ.filter fun o => (∃ e ∈ E, o ≤ e) ∧ ∃ f ∈ F, o ≤ f

lemma mem_refine {E F : Finset (OrbitType G)} {o : OrbitType G} :
    o ∈ refine E F ↔ (∃ e ∈ E, o ≤ e) ∧ ∃ f ∈ F, o ≤ f := by
  simp [refine]

lemma refine_le_left (E F : Finset (OrbitType G)) : InductionLE (refine E F) E :=
  fun _ ho => (mem_refine.mp ho).1

lemma refine_le_right (E F : Finset (OrbitType G)) : InductionLE (refine E F) F :=
  fun _ ho => (mem_refine.mp ho).2

/-- **Two induction sets have a common refinement** (tom Dieck p. 281): the classes below a member
of each form an induction set. The product `p(H)_* x · p(K)_* y` is the push-forward to `G/G`
from `G/H × G/K`, whose isotropy groups lie below `H` and `K`. -/
theorem isInductionSet_refine {E F : Finset (OrbitType G)} (hE : U.IsInductionSet hP E)
    (hF : U.IsInductionSet hP F) : U.IsInductionSet hP (refine E F) := by
  refine (U.isInductionSet_iff_one_mem hP).mpr ?_
  obtain ⟨x, hx⟩ := hE (U.one P)
  obtain ⟨y, hy⟩ := hF (U.one P)
  rw [← U.one_mul P (U.one P)]
  nth_rw 1 [← hx]
  rw [← hy, MackeyFunctor.inductionMap_apply, MackeyFunctor.inductionMap_apply, map_sum]
  refine AddSubgroup.sum_mem _ fun f hf => ?_
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  refine AddSubgroup.sum_mem _ fun e he => ?_
  set A := quotObj G e.out
  set B := quotObj G f.out
  have hpb := IsPullback.of_is_product (prodIsProd A B) hP
  have hmk := DFunLike.congr_fun (U.mackey hpb) (y f)
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, BinaryFan.mk_fst,
    BinaryFan.mk_snd] at hmk
  rw [U.pairing.push_mul, ← hmk, U.pairing.mul_push, ← MackeyFunctor.push_comp_apply,
    hP.hom_ext (prod.fst ≫ hP.from A) (hP.from (A ⨯ B))]
  refine U.toMackeyFunctor.range_push_le_range_inductionMap hP (fun z => ?_) ⟨_, rfl⟩
  refine ⟨OrbitType.mk (stabilizer G z), mem_refine.mpr ⟨⟨e, he, ?_⟩, ⟨f, hf, ?_⟩⟩, le_rfl⟩
  · rw [← OrbitType.mk_out e]
    refine nonempty_fixedPointsSet_quotient_iff.mp
      ⟨⟨toHom (prod.fst : A ⨯ B ⟶ A) z, fun g hg =>
        (map_smul (toHom (prod.fst : A ⨯ B ⟶ A)) g z).symm.trans
          (congrArg _ (mem_stabilizer_iff.mp hg))⟩⟩
  · rw [← OrbitType.mk_out f]
    refine nonempty_fixedPointsSet_quotient_iff.mp
      ⟨⟨toHom (prod.snd : A ⨯ B ⟶ B) z, fun g hg =>
        (map_smul (toHom (prod.snd : A ⨯ B ⟶ B)) g z).symm.trans
          (congrArg _ (mem_stabilizer_iff.mp hg))⟩⟩

/-- There is an induction set below every induction set. -/
theorem exists_isInductionSet_forall_le :
    ∃ D : Finset (OrbitType G), U.IsInductionSet hP D ∧
      ∀ E, U.IsInductionSet hP E → InductionLE D E := by
  classical
  have key : ∀ S : Finset (Finset (OrbitType G)), (∀ E ∈ S, U.IsInductionSet hP E) →
      ∃ D, U.IsInductionSet hP D ∧ ∀ E ∈ S, InductionLE D E := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨_, U.isInductionSet_top hP, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert E S _ ih =>
      intro hS
      obtain ⟨D, hD, hle⟩ := ih fun E' hE' => hS E' (Finset.mem_insert_of_mem hE')
      refine ⟨refine D E, U.isInductionSet_refine hP hD (hS E (Finset.mem_insert_self _ _)),
        fun E' hE' => ?_⟩
      rcases Finset.mem_insert.mp hE' with rfl | hE'
      · exact refine_le_right D _
      · exact (refine_le_left D E).trans (hle E' hE')
  obtain ⟨D, hD, hle⟩ := key (Finset.univ.filter fun E => U.IsInductionSet hP E)
    fun E hE => (Finset.mem_filter.mp hE).2
  exact ⟨D, hD, fun E hE => hle E (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩)⟩

/-- **The defect set** (tom Dieck IV (9.6)): a Green functor `U` has a unique minimal induction
set. Precisely, exactly one induction set `D` is an antichain of conjugacy classes and lies below
every induction set (the minimal induction sets are those equivalent to `D`). -/
theorem existsUnique_defectSet :
    ∃! D : Finset (OrbitType G), IsAntichain (· ≤ ·) (D : Set (OrbitType G)) ∧
      U.IsInductionSet hP D ∧ ∀ E, U.IsInductionSet hP E → InductionLE D E := by
  classical
  obtain ⟨D, hD, hle⟩ := U.exists_isInductionSet_forall_le hP
  -- the maximal elements of `D`
  let D' := D.filter fun o => Maximal (· ∈ D) o
  have hD'D : InductionLE D' D := fun o ho => ⟨o, (Finset.mem_filter.mp ho).1, le_rfl⟩
  have hDD' : InductionLE D D' := fun o ho => by
    obtain ⟨m, hom, hm⟩ := D.exists_le_maximal ho
    exact ⟨m, Finset.mem_filter.mpr ⟨hm.1, hm⟩, hom⟩
  have hanti : IsAntichain (· ≤ ·) (D' : Set (OrbitType G)) := fun o ho o' ho' hne hle' => by
    have hmax := (Finset.mem_filter.mp ho).2
    exact hne (le_antisymm hle' (hmax.2 (Finset.mem_filter.mp ho').1 hle'))
  have hD' : U.IsInductionSet hP D' := fun w => by
    obtain ⟨x, hx⟩ := hD w
    exact U.toMackeyFunctor.range_inductionMap_mono hP hDD' ⟨x, hx⟩
  refine ⟨D', ⟨hanti, hD', fun E hE => hD'D.trans (hle E hE)⟩, ?_⟩
  -- two antichains below each other are equal
  have key : ∀ A B : Finset (OrbitType G), IsAntichain (· ≤ ·) (A : Set (OrbitType G)) →
      InductionLE A B → InductionLE B A → A ⊆ B := fun A B hA hAB hBA o ho => by
    obtain ⟨o', ho', h1⟩ := hAB o ho
    obtain ⟨o'', ho'', h2⟩ := hBA o' ho'
    have : o = o'' := by
      by_contra hne
      exact hA ho ho'' hne (h1.trans h2)
    subst this
    rwa [le_antisymm h1 h2]
  rintro D'' ⟨hanti'', hD'', hle''⟩
  exact Finset.Subset.antisymm (key _ _ hanti'' (hle'' _ hD') (hD'D.trans (hle _ hD'')))
    (key _ _ hanti (hD'D.trans (hle _ hD'')) (hle'' _ hD'))

end GreenFunctor

end TopComb
