module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Connected maps and the triad lemma for `1`-connected maps

A map is `0`-connected if it is surjective on path components (`IsZeroConnected`), and
`1`-connected if it is bijective on path components and surjective on fundamental groups at every
basepoint (`IsOneConnected`): the `k`-connected maps of tom Dieck, *Algebraic Topology*,
Section 6.7, for `k = 0, 1`, as in Section 2 of arXiv:1602.04131.

The triad lemma (tom Dieck, Theorem 6.7.9, for `k = 1`; Proposition 2.3 of arXiv:1602.04131) is
proved for a map `f : X → C ∪ D` with `X = A ∪ B`, `f(A) ⊆ C`, `f(B) ⊆ D`, into a subset `C ∪ D`
of a real normed space covered by finitely many closed convex sets, each contained in `C` or in
`D` (`isOneConnected_of_triad_convexCover`). No structure on `X` is needed.

The proof works with classes of paths. Every point `y` of `C ∪ D` receives an anchor: a point
`x` of `X` with a path from `f x` to `y`, inside `C ∩ D` when `y ∈ C ∩ D`, inside `C` when
`y ∈ C` and inside `D` when `y ∈ D`. A class of paths from `y` to `y'` lifts relative to the
anchors (`Triad.LiftsRel`) if, after conjugation by the anchor paths, it is the image of a class
of paths in `X`. Lifting relative to the anchors is closed under composition; it holds for paths
inside `C` or inside `D` by the hypotheses on `A → C` and `B → D`; locally, `C ∪ D` is
star-shaped about each of its points inside the union of the convex pieces through that point, so
every path in a small neighborhood is homotopic to a composition of two straight segments, each
inside one piece. A connectedness argument on the unit interval (`Triad.liftsRel_of_local`) then
shows that every class of paths lifts.

## Main results

* `IsOneConnected.exists_lift`, `isOneConnected_iff_lift`: lifting classes of paths along a
  `1`-connected map.
* `IsZeroConnected.comp`, `IsOneConnected.comp`, `isOneConnected_homeomorph`,
  `isOneConnected_of_contractibleSpace`: composition, homeomorphisms and maps between
  contractible spaces.
* `isOneConnected_of_triad_convexCover`: the triad lemma for `1`-connected maps.

Used by `papers/1602.04131` (Theorem I).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-! ### Connected maps -/

section Connected

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map is `0`-connected if it is surjective on path components. -/
def IsZeroConnected (f : C(X, Y)) : Prop :=
  ∀ y, ∃ x, Joined (f x) y

/-- A map is `1`-connected if it is bijective on path components and surjective on fundamental
groups at every basepoint. -/
def IsOneConnected (f : C(X, Y)) : Prop :=
  IsZeroConnected f ∧ (∀ x x', Joined (f x) (f x') → Joined x x') ∧
    ∀ x, Function.Surjective (FundamentalGroup.map f x)

end Connected

namespace Triad

/-! ### Classes of paths -/

section PathClass

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

open Path.Homotopic

theorem quotient_map_trans {a b c : Z} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (f : C(Z, W)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p with | mk p =>
  induction q with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)

theorem quotient_map_symm {a b : Z} (p : Path.Homotopic.Quotient a b) (f : C(Z, W)) :
    p.symm.map f = (p.map f).symm := by
  induction p with | mk p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_symm p f.continuous)

theorem quotient_symm_symm {a b : Z} (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  induction p with | mk p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm p)

theorem forall_trans_apply {P : Z → Prop} {a b c : Z} {γ : Path a b} {γ' : Path b c}
    (h : ∀ t, P (γ t)) (h' : ∀ t, P (γ' t)) (t : I) : P ((γ.trans γ') t) := by
  rw [Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

theorem quotient_symm_trans_cancel {a b c : Z} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) : p.symm.trans (p.trans q) = q := by
  rw [← Quotient.trans_assoc, Quotient.symm_trans, Quotient.refl_trans]

theorem quotient_trans_symm_cancel {a b c : Z} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient a c) : p.trans (p.symm.trans q) = q := by
  rw [← Quotient.trans_assoc, Quotient.trans_symm, Quotient.refl_trans]

end PathClass

end Triad

/-! ### Lifting along `1`-connected maps -/

section Lift

variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

open Path.Homotopic Triad

/-- Surjectivity on fundamental groups in terms of classes of loops. -/
theorem surjective_fundamentalGroup_map_iff (f : C(Z, W)) (x : Z) :
    Function.Surjective (FundamentalGroup.map f x) ↔
      ∀ q : Path.Homotopic.Quotient (f x) (f x), ∃ p : Path.Homotopic.Quotient x x,
        p.map f = q := by
  constructor
  · intro h q
    obtain ⟨p, hp⟩ := h (FundamentalGroup.fromPath q)
    exact ⟨p.toPath, congrArg CategoryTheory.End.asHom hp⟩
  · intro h q
    obtain ⟨p, hp⟩ := h q.toPath
    exact ⟨FundamentalGroup.fromPath p, by ext; exact hp⟩

/-- Lifting classes of paths along a `1`-connected map: a class of paths between images of two
points is the image of a class of paths between these points. -/
theorem IsOneConnected.exists_lift {f : C(Z, W)} (hf : IsOneConnected f) (x x' : Z)
    (q : Path.Homotopic.Quotient (f x) (f x')) :
    ∃ p : Path.Homotopic.Quotient x x', p.map f = q := by
  induction q with | mk γ =>
  obtain ⟨ε⟩ := hf.2.1 x x' ⟨γ⟩
  obtain ⟨l, hl⟩ := (surjective_fundamentalGroup_map_iff f x).1 (hf.2.2 x)
    ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (ε.map f.continuous)).symm)
  refine ⟨l.trans (Path.Homotopic.Quotient.mk ε), ?_⟩
  rw [quotient_map_trans, hl, Quotient.trans_assoc, ← Quotient.mk_map, Quotient.symm_trans,
    Quotient.trans_refl]

/-- A map is `1`-connected if and only if it is `0`-connected and every class of paths between
images of two points is the image of a class of paths between these points. -/
theorem isOneConnected_iff_lift (f : C(Z, W)) :
    IsOneConnected f ↔ IsZeroConnected f ∧ ∀ x x' (q : Path.Homotopic.Quotient (f x) (f x')),
      ∃ p : Path.Homotopic.Quotient x x', p.map f = q := by
  refine ⟨fun hf => ⟨hf.1, hf.exists_lift⟩, fun ⟨h0, hl⟩ => ⟨h0, fun x x' ⟨γ⟩ => ?_,
    fun x => (surjective_fundamentalGroup_map_iff f x).2 (hl x x)⟩⟩
  obtain ⟨p, -⟩ := hl x x' (Path.Homotopic.Quotient.mk γ)
  obtain ⟨δ, -⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact ⟨δ⟩

/-- `0`-connected maps are stable under composition. -/
theorem IsZeroConnected.comp {V : Type*} [TopologicalSpace V] {f : C(Z, W)} {g : C(W, V)}
    (hf : IsZeroConnected f) (hg : IsZeroConnected g) : IsZeroConnected (g.comp f) := by
  intro z
  obtain ⟨y, hy⟩ := hg z
  obtain ⟨x, hx⟩ := hf y
  exact ⟨x, (hx.map g.continuous).trans hy⟩

/-- `1`-connected maps are stable under composition. -/
theorem IsOneConnected.comp {V : Type*} [TopologicalSpace V] {f : C(Z, W)} {g : C(W, V)}
    (hf : IsOneConnected f) (hg : IsOneConnected g) : IsOneConnected (g.comp f) := by
  refine (isOneConnected_iff_lift _).2 ⟨hf.1.comp hg.1, fun x x' q => ?_⟩
  obtain ⟨p₁, hp₁⟩ := hg.exists_lift (f x) (f x') q
  obtain ⟨p, hp⟩ := hf.exists_lift x x' p₁
  exact ⟨p, by rw [Path.Homotopic.Quotient.map_comp, hp, hp₁]⟩

/-- Homeomorphisms are `1`-connected. -/
theorem isOneConnected_homeomorph (e : Z ≃ₜ W) : IsOneConnected (e : C(Z, W)) := by
  refine (isOneConnected_iff_lift _).2 ⟨fun y => ⟨e.symm y, by simpa using Joined.refl y⟩,
    fun x x' q => ?_⟩
  induction q with | mk γ =>
  refine ⟨Path.Homotopic.Quotient.mk ((γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
    (e.symm_apply_apply x').symm), ?_⟩
  rw [← Path.Homotopic.Quotient.mk_map]
  congr 1
  ext t
  simp

/-- A map between contractible spaces is `1`-connected. -/
theorem isOneConnected_of_contractibleSpace [ContractibleSpace Z] [ContractibleSpace W]
    (f : C(Z, W)) : IsOneConnected f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Z)
  exact ⟨fun y => ⟨x, PathConnectedSpace.joined _ _⟩, fun _ _ _ => PathConnectedSpace.joined _ _,
    fun _ q => ⟨1, Subsingleton.elim _ _⟩⟩

end Lift

namespace Triad

/-! ### Paths in pieces -/

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Near a point `y`, a finite union of closed sets is the union of the sets through `y`. -/
theorem exists_forall_mem_biUnion {Ks : Finset (Set E)} (hKs : ∀ K ∈ Ks, IsClosed K) (y : E) :
    ∃ ε > 0, ∀ z ∈ ⋃ K ∈ Ks, K, dist z y < ε → ∃ K ∈ Ks, y ∈ K ∧ z ∈ K := by
  classical
  set F := ⋃ K ∈ Ks.filter (y ∉ ·), K
  have hF : IsClosed F := isClosed_biUnion_finset fun K hK => hKs K (Finset.mem_filter.1 hK).1
  have hyF : y ∉ F := by
    simp only [F, mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
    tauto
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl y hyF
  refine ⟨ε, hε, fun z hz hzy => ?_⟩
  obtain ⟨K, hK, hzK⟩ := mem_iUnion₂.1 hz
  by_contra hno
  have hyK : y ∉ K := fun hyK => hno ⟨K, hK, hyK, hzK⟩
  exact hball (Metric.mem_ball.2 hzy) (mem_biUnion (Finset.mem_filter.2 ⟨hK, hyK⟩) hzK)

/-- The straight path between two points of a set containing the segment between them. -/
def segmentPath {Y : Set E} (a b : Y) (h : segment ℝ (a : E) b ⊆ Y) : Path a b where
  toFun t := ⟨Path.segment (a : E) b t, h (by
    rw [← Path.range_segment]
    exact mem_range_self t)⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

@[simp] theorem coe_segmentPath_apply {Y : Set E} (a b : Y) (h : segment ℝ (a : E) b ⊆ Y)
    (t : I) : (segmentPath a b h t : E) = Path.segment (a : E) b t :=
  rfl

theorem segmentPath_mem {Y K : Set E} (hK : Convex ℝ K) (a b : Y) (h : segment ℝ (a : E) b ⊆ Y)
    (ha : (a : E) ∈ K) (hb : (b : E) ∈ K) (t : I) : (segmentPath a b h t : E) ∈ K := by
  rw [coe_segmentPath_apply]
  exact hK.segment_subset ha hb (by rw [← Path.range_segment]; exact mem_range_self t)

/-- Two paths in a star-shaped part `U` of `Y` with the same endpoints are homotopic in `Y`. -/
theorem homotopic_of_starConvex {Y U : Set E} (hUY : U ⊆ Y) {y : E} (hU : StarConvex ℝ y U)
    (hy : y ∈ U) {a b : Y} (p q : Path a b) (hp : ∀ t, (p t : E) ∈ U)
    (hq : ∀ t, (q t : E) ∈ U) : p.Homotopic q := by
  have := hU.contractibleSpace ⟨y, hy⟩
  have ha : (a : E) ∈ U := by simpa using hp 0
  have hb : (b : E) ∈ U := by simpa using hp 1
  let lift : ∀ r : Path a b, (∀ t, (r t : E) ∈ U) →
      Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := fun r hr =>
    { toFun t := ⟨r t, hr t⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp
      target' := by ext; simp }
  have hmap : ∀ r hr, (lift r hr).map (continuous_inclusion hUY) = r := fun r hr => by
    ext t
    rfl
  have h := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_, continuous_inclusion hUY⟩
  rwa [hmap, hmap] at h

end Pieces

/-! ### Lifting relative to anchors -/

section Anchors

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A class `q` of paths from `z` to `z'` lifts relative to anchors `xa`, `β` (with `β z` a path
from `f (xa z)` to `z`) if its conjugate by the anchor paths is the image of a class of paths
from `xa z` to `xa z'`. -/
def LiftsRel (f : C(X, Z)) (xa : Z → X) (β : ∀ z, Path (f (xa z)) z) {z z' : Z}
    (q : Path.Homotopic.Quotient z z') : Prop :=
  ∃ p : Path.Homotopic.Quotient (xa z) (xa z'),
    p.map f = ((Path.Homotopic.Quotient.mk (β z)).trans q).trans
      (Path.Homotopic.Quotient.mk (β z')).symm

variable {f : C(X, Z)} {xa : Z → X} {β : ∀ z, Path (f (xa z)) z}

theorem LiftsRel.trans {z z' z'' : Z} {q : Path.Homotopic.Quotient z z'}
    {r : Path.Homotopic.Quotient z' z''} (hq : LiftsRel f xa β q) (hr : LiftsRel f xa β r) :
    LiftsRel f xa β (q.trans r) := by
  obtain ⟨p, hp⟩ := hq
  obtain ⟨p', hp'⟩ := hr
  refine ⟨p.trans p', ?_⟩
  rw [quotient_map_trans, hp, hp']
  simp only [Path.Homotopic.Quotient.trans_assoc, quotient_symm_trans_cancel]

theorem LiftsRel.cast {z z' w w' : Z} {q : Path.Homotopic.Quotient z z'} (hw : w = z)
    (hw' : w' = z') (hq : LiftsRel f xa β q) : LiftsRel f xa β (q.cast hw hw') := by
  subst hw hw'
  simpa using hq

/-- The path from `0` to `1` in the unit interval given by the identity. -/
def unitIntervalPath : Path (0 : I) 1 where
  toContinuousMap := ContinuousMap.id I
  source' := rfl
  target' := rfl

/-- If every point of `Z` has a neighborhood in which all paths lift relative to the anchors, then
every class of paths in `Z` lifts relative to the anchors. -/
theorem liftsRel_of_local
    (hloc : ∀ y : Z, ∃ N ∈ 𝓝 y, ∀ (z z' : Z) (γ : Path z z'), (∀ t, γ t ∈ N) →
      LiftsRel f xa β (Path.Homotopic.Quotient.mk γ))
    {z z' : Z} (q : Path.Homotopic.Quotient z z') : LiftsRel f xa β q := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  induction q with | mk γ =>
  let g : C(I, Z) := γ.toContinuousMap
  let R : I → I → Prop := fun s t => ∀ r : Path.Homotopic.Quotient s t, LiftsRel f xa β (r.map g)
  have hR : ∀ s t, R s t := by
    refine PreconnectedSpace.induction₂' R (fun s => ?_) ⟨fun s t u hst htu r => ?_⟩
    · obtain ⟨N, hN, hNlift⟩ := hloc (g s)
      have hV : g ⁻¹' N ∈ 𝓝 s := g.continuous.continuousAt.preimage_mem_nhds hN
      filter_upwards [pathComponentIn_mem_nhds hV] with t ht
      have hρ := ht.somePath_mem
      refine ⟨fun r => ?_, fun r => ?_⟩
      · rw [Subsingleton.elim r (Path.Homotopic.Quotient.mk ht.somePath),
          ← Path.Homotopic.Quotient.mk_map]
        exact hNlift _ _ _ fun τ => hρ τ
      · rw [Subsingleton.elim r (Path.Homotopic.Quotient.mk ht.somePath.symm),
          ← Path.Homotopic.Quotient.mk_map]
        exact hNlift _ _ _ fun τ => hρ (σ τ)
    · rw [Subsingleton.elim r ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath t u))), quotient_map_trans]
      exact (hst _).trans (htu _)
  have h := (hR 0 1 (Path.Homotopic.Quotient.mk unitIntervalPath)).cast γ.source.symm
    γ.target.symm
  convert h using 1
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  congr 1

end Anchors

/-! ### Paths inside one part of the target -/

section Restrict

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- A path inside `T` between images of points of `S` lifts, when `f : S → T` is `1`-connected. -/
theorem exists_lift_of_restrict {S : Set X} {T U : Set E} (hTU : T ⊆ U) (f : C(X, U))
    (hST : ∀ s ∈ S, (f s : E) ∈ T)
    (hS : IsOneConnected (⟨fun a : S => ⟨f a, hST a a.2⟩, by fun_prop⟩ : C(S, T)))
    {x x' : X} (hx : x ∈ S) (hx' : x' ∈ S) (γ : Path (f x) (f x')) (hγ : ∀ t, (γ t : E) ∈ T) :
    ∃ p : Path.Homotopic.Quotient x x', p.map f = Path.Homotopic.Quotient.mk γ := by
  let g : C(S, T) := ⟨fun a : S => ⟨f a, hST a a.2⟩, by fun_prop⟩
  let γ' : Path (g ⟨x, hx⟩) (g ⟨x', hx'⟩) :=
    { toFun t := ⟨γ t, hγ t⟩
      continuous_toFun := by fun_prop
      source' := by ext; simp [g]
      target' := by ext; simp [g] }
  obtain ⟨p, hp⟩ := hS.exists_lift ⟨x, hx⟩ ⟨x', hx'⟩ (Path.Homotopic.Quotient.mk γ')
  let incl : C(T, U) := ⟨inclusion hTU, continuous_inclusion hTU⟩
  refine ⟨p.map ⟨Subtype.val, continuous_subtype_val⟩, ?_⟩
  calc (p.map ⟨Subtype.val, continuous_subtype_val⟩).map f
      = p.map (f.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
        Path.Homotopic.Quotient.map_comp.symm
    _ = p.map (incl.comp g) := rfl
    _ = (p.map g).map incl := Path.Homotopic.Quotient.map_comp
    _ = (Path.Homotopic.Quotient.mk γ').map incl := by rw [hp]
    _ = Path.Homotopic.Quotient.mk γ := by
        rw [← Path.Homotopic.Quotient.mk_map]
        rfl

/-- A path inside `T` lifts relative to anchors that lie in `S` and run inside `T` at the points
of `T`, when `f : S → T` is `1`-connected. -/
theorem liftsRel_of_forall_mem {S : Set X} {T U : Set E} (hTU : T ⊆ U) {f : C(X, U)}
    (hST : ∀ s ∈ S, (f s : E) ∈ T)
    (hS : IsOneConnected (⟨fun a : S => ⟨f a, hST a a.2⟩, by fun_prop⟩ : C(S, T)))
    {xa : U → X} {β : ∀ z, Path (f (xa z)) z}
    (hβ : ∀ z : U, (z : E) ∈ T → xa z ∈ S ∧ ∀ t, (β z t : E) ∈ T) {z z' : U} (γ : Path z z')
    (hγ : ∀ t, (γ t : E) ∈ T) : LiftsRel f xa β (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨hz, hβz⟩ := hβ z (by simpa using hγ 0)
  obtain ⟨hz', hβz'⟩ := hβ z' (by simpa using hγ 1)
  exact exists_lift_of_restrict hTU f hST hS hz hz' (((β z).trans γ).trans (β z').symm)
    (forall_trans_apply (P := fun w : U => (w : E) ∈ T)
      (forall_trans_apply (P := fun w : U => (w : E) ∈ T) hβz hγ) fun t => hβz' (σ t))

end Restrict

end Triad

open Triad in
/-- **The triad lemma for `1`-connected maps** (tom Dieck, *Algebraic Topology*, Theorem 6.7.9,
for `k = 1`; Proposition 2.3 of arXiv:1602.04131). Let `X = A ∪ B` be a space and
`f : X → C ∪ D` a map into a subset of a real normed space that is covered by finitely many
closed convex sets, each contained in `C` or in `D`, with `f(A) ⊆ C` and `f(B) ⊆ D`. If
`f|A : A → C` and `f|B : B → D` are `1`-connected and `f|A∩B : A ∩ B → C ∩ D` is `0`-connected,
then `f` is `1`-connected. -/
theorem isOneConnected_of_triad_convexCover {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set X} (hAB : A ∪ B = Set.univ)
    {C D : Set E} (Ks : Finset (Set E))
    (hKs : ∀ K ∈ Ks, IsClosed K ∧ Convex ℝ K ∧ (K ⊆ C ∨ K ⊆ D))
    (hY : C ∪ D = ⋃ K ∈ Ks, K) (f : C(X, ↥(C ∪ D))) (hfA : ∀ a ∈ A, (f a : E) ∈ C)
    (hfB : ∀ b ∈ B, (f b : E) ∈ D)
    (hA : IsOneConnected (⟨fun a : A => ⟨f a, hfA a a.2⟩, by fun_prop⟩ : C(A, C)))
    (hB : IsOneConnected (⟨fun b : B => ⟨f b, hfB b b.2⟩, by fun_prop⟩ : C(B, D)))
    (hAB0 : IsZeroConnected (⟨fun a : ↥(A ∩ B) => ⟨f a, hfA a a.2.1, hfB a a.2.2⟩, by fun_prop⟩ :
      C(↥(A ∩ B), ↥(C ∩ D)))) :
    IsOneConnected f := by
  -- anchors
  have anchor : ∀ y : ↥(C ∪ D), ∃ x : X, ∃ β : Path (f x) y,
      ((y : E) ∈ C → x ∈ A ∧ ∀ t, (β t : E) ∈ C) ∧
        ((y : E) ∈ D → x ∈ B ∧ ∀ t, (β t : E) ∈ D) := by
    intro y
    by_cases hC : (y : E) ∈ C <;> by_cases hD : (y : E) ∈ D
    · obtain ⟨a, ⟨ρ⟩⟩ := hAB0 ⟨y, hC, hD⟩
      exact ⟨a, ρ.map (continuous_inclusion (inter_subset_left.trans subset_union_left)),
        fun _ => ⟨a.2.1, fun t => (ρ t).2.1⟩, fun _ => ⟨a.2.2, fun t => (ρ t).2.2⟩⟩
    · obtain ⟨a, ⟨ρ⟩⟩ := hA.1 ⟨y, hC⟩
      exact ⟨a, ρ.map (continuous_inclusion subset_union_left),
        fun _ => ⟨a.2, fun t => (ρ t).2⟩, fun h => (hD h).elim⟩
    · obtain ⟨a, ⟨ρ⟩⟩ := hB.1 ⟨y, hD⟩
      exact ⟨a, ρ.map (continuous_inclusion subset_union_right), fun h => (hC h).elim,
        fun _ => ⟨a.2, fun t => (ρ t).2⟩⟩
    · exact (y.2.elim hC hD).elim
  choose xa β hβ using anchor
  have hpiece : ∀ {z z' : ↥(C ∪ D)} (γ : Path z z'), (∀ t, (γ t : E) ∈ C) ∨
      (∀ t, (γ t : E) ∈ D) → LiftsRel f xa β (Path.Homotopic.Quotient.mk γ) := by
    rintro z z' γ (hγ | hγ)
    · exact liftsRel_of_forall_mem subset_union_left hfA hA (fun z hz => (hβ z).1 hz) γ hγ
    · exact liftsRel_of_forall_mem subset_union_right hfB hB (fun z hz => (hβ z).2 hz) γ hγ
  -- local lifting
  have hloc : ∀ y : ↥(C ∪ D), ∃ N ∈ 𝓝 y, ∀ (z z' : ↥(C ∪ D)) (γ : Path z z'),
      (∀ t, γ t ∈ N) → LiftsRel f xa β (Path.Homotopic.Quotient.mk γ) := by
    intro y
    obtain ⟨ε, hε, hnear⟩ := exists_forall_mem_biUnion (fun K hK => (hKs K hK).1) (y : E)
    have hKY : ∀ K ∈ Ks, K ⊆ C ∪ D := fun K hK => hY ▸ fun x hx => mem_iUnion₂.2 ⟨K, hK, hx⟩
    have hK : ∀ w : ↥(C ∪ D), dist w y < ε → ∃ K ∈ Ks, (y : E) ∈ K ∧ (w : E) ∈ K :=
      fun w hw => hnear w (hY ▸ w.2) hw
    set V := (C ∪ D) ∩ Metric.ball (y : E) ε
    -- the straight path from `w` to `y` and from `y` to `w`
    have hseg : ∀ w : ↥(C ∪ D), dist w y < ε → ∃ K ∈ Ks, ∃ (h₁ : segment ℝ (w : E) y ⊆ C ∪ D)
        (h₂ : segment ℝ (y : E) w ⊆ C ∪ D), (∀ t, (segmentPath w y h₁ t : E) ∈ K ∩ V) ∧
          ∀ t, (segmentPath y w h₂ t : E) ∈ K ∩ V := by
      intro w hw
      obtain ⟨K, hKKs, hyK, hwK⟩ := hK w hw
      have hconv := (hKs K hKKs).2.1
      have hwy : (w : E) ∈ Metric.ball (y : E) ε := hw
      have hyy : (y : E) ∈ Metric.ball (y : E) ε := Metric.mem_ball_self hε
      have hmem : ∀ (a b : ↥(C ∪ D)) (h : segment ℝ (a : E) b ⊆ C ∪ D), (a : E) ∈ K →
          (b : E) ∈ K → (a : E) ∈ Metric.ball (y : E) ε → (b : E) ∈ Metric.ball (y : E) ε →
          ∀ t, (segmentPath a b h t : E) ∈ K ∩ V := fun a b h ha hb ha' hb' t =>
        ⟨segmentPath_mem hconv a b h ha hb t, (segmentPath a b h t).2,
          segmentPath_mem (convex_ball _ _) a b h ha' hb' t⟩
      have h₁ := (hconv.segment_subset hwK hyK).trans (hKY K hKKs)
      have h₂ := (hconv.segment_subset hyK hwK).trans (hKY K hKKs)
      exact ⟨K, hKKs, h₁, h₂, hmem w y h₁ hwK hyK hwy hyy, hmem y w h₂ hyK hwK hyy hwy⟩
    refine ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε, fun z z' γ hγ => ?_⟩
    obtain ⟨K, hKKs, h₁, -, hp₁, -⟩ := hseg z (by simpa using hγ 0)
    obtain ⟨K', hKKs', -, h₂, -, hp₂⟩ := hseg z' (by simpa using hγ 1)
    have hstar : StarConvex ℝ (y : E) V := by
      rw [starConvex_iff_segment_subset]
      intro w hw
      obtain ⟨K, hKKs, -, h₂, -, hp⟩ := hseg ⟨w, hw.1⟩ hw.2
      intro u hu
      rw [← Path.range_segment] at hu
      obtain ⟨t, rfl⟩ := hu
      exact (hp t).2
    have hhom : γ.Homotopic ((segmentPath z y h₁).trans (segmentPath y z' h₂)) :=
      homotopic_of_starConvex inter_subset_left hstar ⟨y.2, Metric.mem_ball_self hε⟩ _ _
        (fun t => ⟨(γ t).2, hγ t⟩)
        (forall_trans_apply (P := fun w : ↥(C ∪ D) => (w : E) ∈ V) (fun t => (hp₁ t).2)
          fun t => (hp₂ t).2)
    rw [Path.Homotopic.Quotient.eq.2 hhom, Path.Homotopic.Quotient.mk_trans]
    refine (hpiece _ ?_).trans (hpiece _ ?_)
    · exact ((hKs K hKKs).2.2.imp (fun h t => h (hp₁ t).1) fun h t => h (hp₁ t).1)
    · exact ((hKs K' hKKs').2.2.imp (fun h t => h (hp₂ t).1) fun h t => h (hp₂ t).1)
  have hall : ∀ {z z' : ↥(C ∪ D)} (q : Path.Homotopic.Quotient z z'), LiftsRel f xa β q :=
    fun q => liftsRel_of_local hloc q
  -- the basepoints
  have hbase : ∀ x : X, ∃ e : Path.Homotopic.Quotient x (xa (f x)),
      e.map f = (Path.Homotopic.Quotient.mk (β (f x))).symm := by
    intro x
    rcases (hAB ▸ mem_univ x : x ∈ A ∪ B) with hx | hx
    · obtain ⟨h₁, h₂⟩ := (hβ (f x)).1 (hfA x hx)
      exact exists_lift_of_restrict subset_union_left f hfA hA hx h₁ (β (f x)).symm
        fun t => h₂ (σ t)
    · obtain ⟨h₁, h₂⟩ := (hβ (f x)).2 (hfB x hx)
      exact exists_lift_of_restrict subset_union_right f hfB hB hx h₁ (β (f x)).symm
        fun t => h₂ (σ t)
  have hlift : ∀ x x' (q : Path.Homotopic.Quotient (f x) (f x')),
      ∃ p : Path.Homotopic.Quotient x x', p.map f = q := by
    intro x x' q
    obtain ⟨p, hp⟩ := hall q
    obtain ⟨e, he⟩ := hbase x
    obtain ⟨e', he'⟩ := hbase x'
    refine ⟨(e.trans p).trans e'.symm, ?_⟩
    rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, he, hp, he',
      quotient_symm_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc, quotient_symm_trans_cancel,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  exact (isOneConnected_iff_lift f).2 ⟨fun y => ⟨xa y, ⟨β y⟩⟩, hlift⟩

end TopComb
