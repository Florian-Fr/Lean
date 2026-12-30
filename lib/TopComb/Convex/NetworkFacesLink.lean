module

public import TopComb.Convex.NetworkFaces
public import TopComb.Convex.NetworkRank
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connectivity of links of faces of network polyhedra

From a relative interior point, move in a direction keeping the prescribed
equalities tight. Boundedness makes some inequality tight first. A tie gives
a common point of the corresponding faces. Nearby directions can only select
among the tied indices. The punctured space of normalized directions is
connected as soon as the face has dimension at least two.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace TopComb.Network

namespace Directions

private def Wins {E Y : Type*} (f : E → Y → ℝ) (x : Y) (i : E) : Prop :=
  ∀ j, f j x ≤ f i x

private theorem equal_of_ties {E Y : Type*} [Finite E] [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) {f : E → Y → ℝ} (hf : ∀ i, Continuous (f i))
    (u : E → ℝ) (ht : ∀ x ∈ S, ∀ i j, Wins f x i → Wins f x j → u i = u j)
    {x y : Y} (hx : x ∈ S) (hy : y ∈ S) {i j : E} (hi : Wins f x i) (hj : Wins f y j) :
    u i = u j := by
  let : Nonempty E := ⟨i⟩
  let P := fun x y => ∀ i j, Wins f x i → Wins f y j → u i = u j
  suffices h : P x y from h i j hi hj
  refine hS.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    have hn : ∀ᶠ b in 𝓝 a, ∀ j, Wins f b j → Wins f a j := by
      rw [eventually_all]
      intro j
      by_cases h : Wins f a j
      · exact Eventually.of_forall fun _ _ => h
      · obtain ⟨k,hk⟩ := not_forall.mp h
        filter_upwards [(hf j).continuousAt.eventually_lt (hf k).continuousAt
          (lt_of_not_ge hk)] with b hb hw
        exact (hb.not_ge (hw k)).elim
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hn] with b hb i j hi hj
    exact ht a ha i j hi (hb j hj)
  · intro a b c _ _ _ hab hbc i j hi hj
    obtain ⟨k,hk⟩ := Finite.exists_max (fun k => f k b)
    exact (hab i k hi hk).trans (hbc k j hk hj)
  · intro a b _ _ hab i j hi hj
    exact (hab j i hj hi).symm

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {o : V}

private abbrev Dir (G : Network V E) (F : Finset E) (o : V) := (G.values F o).ker

private theorem connected [Fintype V] (G : Network V E) (o : V)
    (hc : F.card + 3 ≤ Fintype.card V) :
    IsPreconnected ({0}ᶜ : Set (Dir G F o)) := by
  have hr := (G.values F o).finrank_range_add_finrank_ker
  have hs := (G.values F o).range.finrank_le
  simp only [Module.finrank_pi, Fintype.card_option, Fintype.card_coe] at hr hs
  have h : 1 < Module.rank ℝ (Dir G F o) := by
    rw [← Module.finrank_eq_rank, Nat.one_lt_cast]
    unfold Dir
    omega
  exact (isConnected_compl_singleton_of_one_lt_rank h 0).isPreconnected

private theorem free (q : Dir G F o) : G.Free F q := by
  intro i hi
  have h : G.values F o q = 0 := q.property
  exact congrFun h (some ⟨i,hi⟩)

private theorem decreases (hb : G.Bounded) (q : Dir G F o) (hq : q ≠ 0) :
    ∃ e, G.grad q e < 0 := by
  by_contra! h
  have hm : G.values F o q = 0 := q.property
  have ho : q.val o = 0 := congrFun hm none
  exact hq (Subtype.ext (funext fun a => (hb q h a o).trans ho))

private def slope (G : Network V E) (h : E → ℝ) (p : V → ℝ) (F : Finset E) (o : V)
    (e : E) (q : Dir G F o) : ℝ := -G.grad q e / (h e + G.grad p e)

private theorem continuous_slope (G : Network V E) (h : E → ℝ) (p : V → ℝ)
    (F : Finset E) (o : V) (e : E) : Continuous (slope G h p F o e) := by
  unfold slope grad
  have hc (v : V) : Continuous (fun q : Dir G F o => q.val v) := by
    exact (show Continuous (fun s : V → ℝ => s v) from continuous_apply v).comp continuous_subtype_val
  exact ((hc (G.dst e)).sub (hc (G.src e))).neg.div_const _


variable {p : V → ℝ} {i j : E}

private theorem boundary (hb : G.Bounded)
    (ho : ∀ e ∉ F, 0 < h e + G.grad p e) (hp : ∀ e ∈ F, h e + G.grad p e = 0)
    (q : Dir G F o) (hq : q ≠ 0)
    (hi : Wins (slope G h p F o) q i) (hj : Wins (slope G h p F o) q j) :
    i ∉ F ∧ j ∉ F ∧ G.Valid h (insert i (insert j F)) := by
  let m := slope G h p F o i q
  obtain ⟨e,he⟩ := decreases hb q hq
  have he' : e ∉ F := fun ha => he.ne (free q e ha)
  have hm : 0 < m := (div_pos (neg_pos.mpr he) (ho e he')).trans_le (hi e)
  have hw {a : E} (ha : Wins (slope G h p F o) q a) :
      a ∉ F ∧ m * (h a + G.grad p a) + G.grad q a = 0 := by
    have hm' : m = -G.grad q a / (h a + G.grad p a) := le_antisymm (ha i) (hi a)
    have hnf : a ∉ F := by
      intro hf
      rw [hp a hf,div_zero] at hm'
      exact hm.ne' hm'
    exact ⟨hnf,by rw [(eq_div_iff (ho a hnf).ne').mp hm',neg_add_cancel]⟩
  obtain ⟨hi',hi''⟩ := hw hi
  obtain ⟨hj',hj''⟩ := hw hj
  let w : V → ℝ := fun a => p a + q.val a / m
  have hw' (a) : (h a + G.grad w a) * m = m * (h a + G.grad p a) + G.grad q a := by
    unfold w grad
    field_simp
    ring
  refine ⟨hi',hj',w,fun a => ?_,fun a ha => ?_⟩
  · apply nonneg_of_mul_nonneg_left _ hm
    rw [hw']
    by_cases hf : a ∈ F
    · rw [hp a hf,free q a hf,mul_zero,add_zero]
    · have hu : -G.grad q a ≤ m * (h a + G.grad p a) :=
        (div_le_iff₀ (ho a hf)).mp (hi a)
      linarith
  · apply mul_right_cancel₀ hm.ne'
    rw [hw',zero_mul]
    simp only [mem_insert] at ha
    rcases ha with rfl|rfl|ha
    · exact hi''
    · exact hj''
    · rw [hp a ha,free q a ha,mul_zero,add_zero]


private theorem realize (ho : ∀ e ∉ F, 0 < h e + G.grad p e)
    (hp : ∀ e ∈ F, h e + G.grad p e = 0) (o : V)
    (hi : i ∉ F) (hv : G.Valid h (insert i F)) :
    ∃ q : Dir G F o, q ≠ 0 ∧ Wins (slope G h p F o) q i := by
  obtain ⟨r,hr,he⟩ := hv
  let w : V → ℝ := fun a => (r a - p a) - (r o - p o)
  have hg (a) : G.grad w a = G.grad r a - G.grad p a := by
    unfold w grad
    ring
  have hw : w ∈ Dir G F o := by
    change G.values F o w = 0
    ext a
    rcases a with _|⟨a,ha⟩
    · exact sub_self _
    · change G.grad w a = 0
      rw [hg]
      linarith [hp a ha,he a (mem_insert_of_mem ha)]
  let q : Dir G F o := ⟨w,hw⟩
  have hu : slope G h p F o i q = 1 := by
    unfold slope
    apply (div_eq_iff (ho i hi).ne').mpr
    change -G.grad w i = _
    rw [hg]
    linarith [he i (mem_insert_self _ _)]
  refine ⟨q,?_,fun a => ?_⟩
  · intro hq
    rw [hq] at hu
    change -((0 : ℝ) - 0) / _ = 1 at hu
    simp at hu
  · rw [hu]
    by_cases ha : a ∈ F
    · rw [slope,free q a ha,neg_zero,zero_div]
      exact zero_le_one
    · apply (div_le_iff₀ (ho a ha)).mpr
      change -G.grad w a ≤ _
      rw [hg]
      linarith [hr a]

end Directions


open Directions in
/-- On a face of dimension at least two, any labeling of the incident
facets that agrees on adjacent facets is constant. -/
theorem link_connected {V E : Type*} [Fintype V] [Fintype E] {G : Network V E}
    {h : E → ℝ} {F : Finset E} (hb : G.Bounded) (hs : G.Simple h)
    (hv : G.Valid h F) (hc : F.card + 3 ≤ Fintype.card V) (u : E → ℝ)
    (hu : ∀ i ∈ G.link h F, ∀ j ∈ G.link h F,
      i ≠ j → G.Valid h (insert i (insert j F)) → u i = u j) :
    ∀ i ∈ G.link h F, ∀ j ∈ G.link h F, u i = u j := by
  intro i hi j hj
  obtain ⟨p,ho,hp⟩ := simple_strict hs hv
  let o := G.src i
  obtain ⟨hi,hvi⟩ := (G.mem_link).mp hi
  obtain ⟨hj,hvj⟩ := (G.mem_link).mp hj
  obtain ⟨a,ha,hwa⟩ := realize ho hp o hi hvi
  obtain ⟨b,hb',hwb⟩ := realize ho hp o hj hvj
  refine equal_of_ties (connected G o hc) (continuous_slope G h p F o)
    u ?_ (x := a) (y := b) ha hb' hwa hwb
  intro q hq v w hv hw
  by_cases he : v = w
  · rw [he]
  obtain ⟨hv',hw',h⟩ := boundary hb ho hp q hq hv hw
  apply hu v _ w _ he h
  · rw [G.mem_link]
    exact ⟨hv',h.subset (insert_subset_insert v (subset_insert _ _))⟩
  · rw [G.mem_link]
    exact ⟨hw',h.subset (subset_insert _ _)⟩

end TopComb.Network
