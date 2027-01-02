module

import TopComb.Boxicity.IntersectionDimension
import TopComb.Boxicity.Interval

/-! Guards the definitions of boxicity, interval graphs, intersection dimension
and covering number, and their relations. -/
open TopComb.Boxicity

/--
info: def TopComb.Boxicity.intersectionDim.{u} : {V : Type u} → Set (SimpleGraph V) → SimpleGraph
    V → ℕ :=
fun {V : Type u} (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) =>
  sInf {ℓ : ℕ | ∃ (H : Fin ℓ → SimpleGraph V), (∀ (i : Fin ℓ), H i ∈ 𝒜) ∧ G = ⨅ (i : Fin ℓ),
    H i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.intersectionDim

/--
info: 'TopComb.Boxicity.intersectionDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.intersectionDim

/--
info: def TopComb.Boxicity.coveringNumber.{u} : {V : Type u} → Set (SimpleGraph V) → SimpleGraph V
    → ℕ :=
fun {V : Type u} (𝒜 : Set (SimpleGraph V)) (G : SimpleGraph V) =>
  sInf {ℓ : ℕ | ∃ (H : Fin ℓ → SimpleGraph V), (∀ (i : Fin ℓ), H i ∈ 𝒜) ∧ G = ⨆ (i : Fin ℓ),
    H i}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.coveringNumber

/--
info: 'TopComb.Boxicity.coveringNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.coveringNumber

/--
info: TopComb.Boxicity.coveringNumber_eq_intersectionDim_compl.{u} {V : Type u} (𝒜 : Set
    (SimpleGraph V))
  (G : SimpleGraph V) : coveringNumber 𝒜 G = intersectionDim {H | Hᶜ ∈ 𝒜} Gᶜ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.coveringNumber_eq_intersectionDim_compl

/--
info: 'TopComb.Boxicity.coveringNumber_eq_intersectionDim_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.coveringNumber_eq_intersectionDim_compl

/--
info: TopComb.Boxicity.exists_eq_iInf.{u} {V : Type u} {𝒜 : Set (SimpleGraph V)} [Finite V]
  (h𝒜 : ∀ (u v : V), ⊤ \ SimpleGraph.edge u v ∈ 𝒜) (G : SimpleGraph V) : ∃ ℓ H, (∀ (i : Fin ℓ), H
    i ∈ 𝒜) ∧ G = ⨅ i, H i
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.exists_eq_iInf

/--
info: 'TopComb.Boxicity.exists_eq_iInf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.exists_eq_iInf

/--
info: TopComb.Boxicity.exists_eq_iInf_intersectionDim.{u} {V : Type u} {𝒜 : Set (SimpleGraph V)}
    {G : SimpleGraph V}
  (h : ∃ ℓ H, (∀ (i : Fin ℓ), H i ∈ 𝒜) ∧ G = ⨅ i, H i) :
  ∃ H, (∀ (i : Fin (intersectionDim 𝒜 G)), H i ∈ 𝒜) ∧ G = ⨅ i, H i
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.exists_eq_iInf_intersectionDim

/--
info: 'TopComb.Boxicity.exists_eq_iInf_intersectionDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.exists_eq_iInf_intersectionDim

/--
info: TopComb.Boxicity.intersectionDim_top.{u} {V : Type u} (𝒜 : Set (SimpleGraph V)) :
    intersectionDim 𝒜 ⊤ = 0
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.intersectionDim_top

/--
info: 'TopComb.Boxicity.intersectionDim_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.intersectionDim_top

/--
info: TopComb.Boxicity.intersectionDim_anti.{u} {V : Type u} {𝒜 : Set (SimpleGraph V)} [Finite V]
    {ℬ : Set (SimpleGraph V)}
  (h : 𝒜 ⊆ ℬ) (h𝒜 : ∀ (u v : V), ⊤ \ SimpleGraph.edge u v ∈ 𝒜) (G : SimpleGraph V) :
  intersectionDim ℬ G ≤ intersectionDim 𝒜 G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.intersectionDim_anti

/--
info: 'TopComb.Boxicity.intersectionDim_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.intersectionDim_anti

/--
info: TopComb.Boxicity.intersectionDim_comap_le.{u, v} {V : Type u} {W : Type v} {𝒜 : Set
    (SimpleGraph V)} [Finite V]
  {ℬ : Set (SimpleGraph W)} (h𝒜 : ∀ (u v : V), ⊤ \ SimpleGraph.edge u v ∈ 𝒜) (f : W ↪ V)
  (hf : ∀ H ∈ 𝒜, SimpleGraph.comap (⇑f) H ∈ ℬ) (G : SimpleGraph V) :
  intersectionDim ℬ (SimpleGraph.comap (⇑f) G) ≤ intersectionDim 𝒜 G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.intersectionDim_comap_le

/--
info: 'TopComb.Boxicity.intersectionDim_comap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.intersectionDim_comap_le

/--
info: def TopComb.Boxicity.IsBoxRepresentation.{u_1} : {V : Type u_1} →
  {d : ℕ} → SimpleGraph V → (V → Fin d → ℝ) → (V → Fin d → ℝ) → Prop :=
fun {V} {d} G a b =>
  (∀ (v : V), a v ≤ b v) ∧ ∀ (u v : V), u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩ Set.Icc (a v)
    (b v)).Nonempty)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.IsBoxRepresentation

/--
info: 'TopComb.Boxicity.IsBoxRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsBoxRepresentation

/--
info: def TopComb.Boxicity.boxicity.{u_1} : {V : Type u_1} → SimpleGraph V → ℕ :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  sInf {d : ℕ | ∃ (a : V → Fin d → ℝ) (b : V → Fin d → ℝ), IsBoxRepresentation G a b}
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.boxicity

/--
info: 'TopComb.Boxicity.boxicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.boxicity

/--
info: def TopComb.Boxicity.IsIntervalGraph.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V : Type u_1} (G : SimpleGraph V) =>
  ∃ (a : V → ℝ) (b : V → ℝ),
    (∀ (v : V), a v ≤ b v) ∧ ∀ (u v : V), u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩
    Set.Icc (a v) (b v)).Nonempty)
-/
#guard_msgs (whitespace := lax) in
set_option pp.funBinderTypes true in
#print TopComb.Boxicity.IsIntervalGraph

/--
info: 'TopComb.Boxicity.IsIntervalGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsIntervalGraph

/--
info: def TopComb.Boxicity.IsC4Free.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V} G => ¬(SimpleGraph.cycleGraph 4).IsIndContained G
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.IsC4Free

/--
info: 'TopComb.Boxicity.IsC4Free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsC4Free

/--
info: @[reducible] def TopComb.Boxicity.twoK2 : SimpleGraph (Fin 2 ⊕ Fin 2) :=
SimpleGraph.completeGraph (Fin 2) ⊕g SimpleGraph.completeGraph (Fin 2)
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.twoK2

/--
info: 'TopComb.Boxicity.twoK2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.twoK2

/--
info: def TopComb.Boxicity.IsTwoK2Free.{u_1} : {V : Type u_1} → SimpleGraph V → Prop :=
fun {V} G => ¬twoK2.IsIndContained G
-/
#guard_msgs (whitespace := lax) in
#print TopComb.Boxicity.IsTwoK2Free

/--
info: 'TopComb.Boxicity.IsTwoK2Free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsTwoK2Free

/--
info: TopComb.Boxicity.exists_isBoxRepresentation_iff.{u_1} {V : Type u_1} {d : ℕ} {G :
    SimpleGraph V} :
  (∃ a b, IsBoxRepresentation G a b) ↔ ∃ H, (∀ (i : Fin d), H i ∈ {H | IsIntervalGraph H}) ∧ G =
    ⨅ i, H i
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.exists_isBoxRepresentation_iff

/--
info: 'TopComb.Boxicity.exists_isBoxRepresentation_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.exists_isBoxRepresentation_iff

/--
info: TopComb.Boxicity.boxicity_eq_intersectionDim.{u_1} {V : Type u_1} (G : SimpleGraph V) :
  boxicity G = intersectionDim {H | IsIntervalGraph H} G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.boxicity_eq_intersectionDim

/--
info: 'TopComb.Boxicity.boxicity_eq_intersectionDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.boxicity_eq_intersectionDim

/--
info: TopComb.Boxicity.isIntervalGraph_top_sdiff_edge.{u_1} {V : Type u_1} (u v : V) :
  IsIntervalGraph (⊤ \ SimpleGraph.edge u v)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.isIntervalGraph_top_sdiff_edge

/--
info: 'TopComb.Boxicity.isIntervalGraph_top_sdiff_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.isIntervalGraph_top_sdiff_edge

/--
info: TopComb.Boxicity.exists_isBoxRepresentation.{u_1} {V : Type u_1} [Finite V] (G :
    SimpleGraph V) :
  ∃ d a b, IsBoxRepresentation G a b
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.exists_isBoxRepresentation

/--
info: 'TopComb.Boxicity.exists_isBoxRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.exists_isBoxRepresentation

/--
info: TopComb.Boxicity.exists_isBoxRepresentation_boxicity.{u_1} {V : Type u_1} [Finite V] (G :
    SimpleGraph V) :
  ∃ a b, IsBoxRepresentation G a b
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.exists_isBoxRepresentation_boxicity

/--
info: 'TopComb.Boxicity.exists_isBoxRepresentation_boxicity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.exists_isBoxRepresentation_boxicity

/--
info: TopComb.Boxicity.isC4Free_iff_isTwoK2Free_compl.{u_1} {V : Type u_1} {G : SimpleGraph V} :
    IsC4Free G ↔ IsTwoK2Free Gᶜ
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.isC4Free_iff_isTwoK2Free_compl

/--
info: 'TopComb.Boxicity.isC4Free_iff_isTwoK2Free_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.isC4Free_iff_isTwoK2Free_compl

/--
info: TopComb.Boxicity.isTwoK2Free_iff.{u_1} {V : Type u_1} {G : SimpleGraph V} :
  IsTwoK2Free G ↔
    ∀ (x y z w : V),
      G.Adj x y → G.Adj z w → x ≠ z → x ≠ w → y ≠ z → y ≠ w → G.Adj x z ∨ G.Adj x w ∨ G.Adj y z ∨
    G.Adj y w
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.isTwoK2Free_iff

/--
info: 'TopComb.Boxicity.isTwoK2Free_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.isTwoK2Free_iff

/--
info: TopComb.Boxicity.IsIntervalGraph.isC4Free.{u_1} {V : Type u_1} {G : SimpleGraph V} (hG :
    IsIntervalGraph G) : IsC4Free G
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.IsIntervalGraph.isC4Free

/--
info: 'TopComb.Boxicity.IsIntervalGraph.isC4Free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsIntervalGraph.isC4Free

/--
info: TopComb.Boxicity.IsC4Free.comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} {G : SimpleGraph
    V} (hG : IsC4Free G)
  (f : W ↪ V) : IsC4Free (SimpleGraph.comap (⇑f) G)
-/
#guard_msgs (whitespace := lax) in
#check TopComb.Boxicity.IsC4Free.comap

/--
info: 'TopComb.Boxicity.IsC4Free.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Boxicity.IsC4Free.comap
