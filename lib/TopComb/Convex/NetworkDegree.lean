module

public import TopComb.Convex.NetworkBalance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The degree of a list of support vectors

Expand the first vector over the facets after translating it to vanish
on the defining equations of the face. Balancing in dimension one makes
the value independent of the translation. Interchanging the order of
two facet sums then proves symmetry in all dimensions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} {G : Network V E} {h : E → ℝ} {F : Finset E} {i j : E}

variable [Fintype E] {x y : E → ℝ} {p q : V → ℝ} {L : List (E → ℝ)}

def adjust (G : Network V E) (F : Finset E) (x : E → ℝ) : V → ℝ :=
  if ha : ∃ p, ∀ i ∈ F, x i + G.grad p i = 0 then ha.choose else 0

def normAt (G : Network V E) (F : Finset E) (x : E → ℝ) (i : E) : ℝ :=
  x i + G.grad (G.adjust F x) i

omit [Fintype E] in
theorem normAt_zero (hs : G.Simple h) (hf : G.Valid h F) (x : E → ℝ) :
    ∀ i ∈ F, G.normAt F x i = 0 := by
  unfold normAt adjust
  rw [dite_eq_left (hs F hf x)]
  exact (hs F hf x).choose_spec

def degree (G : Network V E) (h : E → ℝ) (F : Finset E) : List (E → ℝ) → ℝ
  | [] => 1
  | x :: L => ∑ i ∈ G.link h F, G.normAt F x i * G.degree h (insert i F) L

def Balanced (G : Network V E) (h : E → ℝ) (F : Finset E) (L : List (E → ℝ)) : Prop :=
  ∀ q, G.Free F q → ∑ i ∈ G.link h F, G.grad q i * G.degree h (insert i F) L = 0

theorem Balanced.expand (bal : G.Balanced h F L) (hs : G.Simple h) (hf : G.Valid h F)
    (hp : ∀ i ∈ F, x i + G.grad p i = 0) :
    G.degree h F (x :: L) = ∑ i ∈ G.link h F, (x i + G.grad p i) * G.degree h (insert i F) L := by
  have hed (i : E) : G.normAt F x i - (x i + G.grad p i) = G.grad (G.adjust F x - p) i := by
    simp only [normAt,grad,Pi.sub_apply]; ring
  rw [degree,← sub_eq_zero,← sum_sub_distrib]
  simp_rw [← sub_mul,hed]
  apply bal
  intro i hi
  rw [← hed,hp i hi,normAt_zero hs hf x i hi,sub_zero]

theorem link_subset (G : Network V E) (h : E → ℝ) (F : Finset E) (i : E) :
    G.link h (insert i F) ⊆ G.link h F := by
  intro j hj
  obtain ⟨hj,hv⟩ := G.mem_link.mp hj
  exact G.mem_link.mpr ⟨fun h => hj (mem_insert_of_mem h),
    hv.subset (insert_subset_insert j (subset_insert ..))⟩

theorem link_iff (G : Network V E) (h : E → ℝ) (F : Finset E) (i j : E)
    (hi : i ∈ G.link h F) (hj : j ∈ G.link h F) :
    j ∈ G.link h (insert i F) ↔ i ∈ G.link h (insert j F) := by
  simp only [mem_link, mem_insert, (G.mem_link.mp hi).1, (G.mem_link.mp hj).1,
    or_false,insert_comm j i,eq_comm (a:=j) (b:=i)]

theorem double_sum (G : Network V E) (h : E → ℝ) (F : Finset E)
    (w : E → E → ℝ) :
    (∑ i ∈ G.link h F, ∑ j ∈ G.link h (insert i F), w i j) =
    ∑ i ∈ G.link h F, ∑ j ∈ G.link h (insert i F), w j i := by
  have aux (v : E → E → ℝ) (i : E) :
      ∑ j ∈ G.link h (insert i F), v i j =
        ∑ j ∈ G.link h F, if j ∈ G.link h (insert i F) then v i j else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (G.link_subset h F i)]
  simp_rw [aux w,aux (fun i j => w j i)]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [G.link_iff h F i j hi hj]


/-- The two face expansions commute. The correction terms involving the
chosen normal cancel separately at each facet. -/
private theorem exchange (hs : G.Simple h)
    (bal : ∀ i ∈ G.link h F, G.Balanced h (insert i F) L)
    (hx : ∀ i ∈ F, x i + G.grad p i = 0) (hy : ∀ i ∈ F, y i + G.grad q i = 0) :
    (∑ i ∈ G.link h F, (x i + G.grad p i) * G.degree h (insert i F) (y :: L)) =
      ∑ i ∈ G.link h F, (y i + G.grad q i) * G.degree h (insert i F) (x :: L) := by
  let a := x + G.grad p
  let b := y + G.grad q
  let D (i j : E) := G.degree h (insert j (insert i F)) L
  have H (i : E) (hi : i ∈ G.link h F) :
      a i * G.degree h (insert i F) (y :: L) - b i * G.degree h (insert i F) (x :: L) =
      (∑ j ∈ G.link h (insert i F), a i * b j * D i j) -
        ∑ j ∈ G.link h (insert i F), b i * a j * D i j := by
    obtain ⟨he,hv⟩ := G.mem_link.mp hi
    obtain ⟨v,hv',he'⟩ := hs.normal he hv
    have step (y : E → ℝ) (q : V → ℝ) (hy : ∀ j ∈ F, y j + G.grad q j = 0) :
        G.degree h (insert i F) (y :: L) = ∑ j ∈ G.link h (insert i F),
          ((y j + G.grad q j) - (y i + G.grad q i) * G.grad v j) * D i j := by
      let w := q - (y i + G.grad q i) • v
      have hw (j : E) : y j + G.grad w j = (y j + G.grad q j) -
          (y i + G.grad q i) * G.grad v j := by
        simp only [w,grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
      have hz : ∀ j ∈ insert i F, y j + G.grad w j = 0 := by
        intro j hj
        rw [hw]
        rcases mem_insert.mp hj with rfl|hj
        · rw [he',mul_one,sub_self]
        · rw [hy j hj,hv' j hj,mul_zero,sub_zero]

      rw [(bal i hi).expand hs hv hz]
      simp_rw [hw]
      rfl
    rw [step y q hy,step x p hx,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [a,b,Pi.add_apply]
    ring
  have hh := sum_congr (s₁ := G.link h F) rfl H
  rw [sum_sub_distrib,sum_sub_distrib,G.double_sum h F (fun i j => a i * b j * D i j)] at hh
  have hx' (i j : E) : a j * b i * D j i = b i * a j * D i j := by
    unfold D
    rw [insert_comm, mul_comm (a j)]
  simp_rw [hx',sub_self,sub_eq_zero] at hh
  exact hh

def Ample (G : Network V E) (h a : E → ℝ) : Prop :=
  ∀ D, G.Valid h D → G.Strict a D

variable [Fintype V] (hb : G.Bounded) (hs : G.Simple h) (hf : G.Valid h F)

include hb hs hf

theorem balanced (hc : F.card + L.length + 2 = Fintype.card V) :
    G.Balanced h F L := by
  induction L generalizing F with
  | nil =>
    intro v hv
    simp only [degree, mul_one]
    exact link_balance hb hs hf hc hv
  | cons x L ih =>
    have hbal : ∀ i ∈ G.link h F, G.Balanced h (insert i F) L := by
      intro i hi
      obtain ⟨he,hv⟩ := G.mem_link.mp hi
      exact ih hv (by rw [card_insert_of_notMem he]; simp only [List.length_cons] at hc; omega)
    intro v hv
    have heq := exchange (x := 0) (p := v) (y := x) (q := G.adjust F x) hs hbal
      (fun j hj => by simp [hv j hj]) (normAt_zero hs hf x)
    simp only [Pi.zero_apply,zero_add] at heq
    rw [heq]
    refine sum_eq_zero fun i hi => ?_
    rw [(hbal i hi).expand (p := 0) (x := 0) hs (G.mem_link.mp hi).2
      (fun j _ => by simp [grad])]
    simp [grad]

theorem degree_at (hc : F.card + L.length + 2 = Fintype.card V)
    (hp : ∀ i ∈ F, x i + G.grad p i = 0) :
    G.degree h F (x :: L) = ∑ i ∈ G.link h F, (x i + G.grad p i) *
      G.degree h (insert i F) L :=
  (balanced hb hs hf hc).expand hs hf hp

theorem degree_expand (hc : F.card + L.length + 2 = Fintype.card V)
    (hx : ∀ i ∈ F, x i = 0) :
    G.degree h F (x :: L) = ∑ i ∈ G.link h F, x i * G.degree h (insert i F) L := by
  simpa [grad] using degree_at (p := 0) (x := x) hb hs hf hc (fun i hi => by simp [hx i hi, grad])

theorem degree_translate (hc : F.card + L.length + 2 = Fintype.card V)
    (x : E → ℝ) (p : V → ℝ) :
    G.degree h F ((x + G.grad p) :: L) = G.degree h F (x :: L) := by
  have he (i : E) : (x + G.grad p) i + G.grad (G.adjust F x - p) i = G.normAt F x i := by
    simp only [normAt, Pi.add_apply,grad,Pi.sub_apply]; ring
  rw [degree_at hb hs hf hc (p := G.adjust F x - p) (x := x + G.grad p)
    (fun j hj => by rw [he,normAt_zero hs hf x j hj])]
  simp_rw [he]
  rfl


theorem degree_swap (hc : F.card + L.length + 3 = Fintype.card V) (x y : E → ℝ) :
    G.degree h F (x::y::L) = G.degree h F (y::x::L) := by
  exact exchange hs (fun i hi => balanced hb hs (G.mem_link.mp hi).2
    (by rw [card_insert_of_notMem (G.mem_link.mp hi).1]; omega))
    (p := G.adjust F x) (q := G.adjust F y) (x := x) (y := y)
    (normAt_zero hs hf x) (normAt_zero hs hf y)

theorem degree_pos (hc : F.card + L.length + 1 = Fintype.card V)
    (ha : ∀ a ∈ L, ∀ D, F ⊆ D → G.Valid h D → G.Strict a D) : 0 < G.degree h F L := by
  induction L generalizing F with
  | nil => exact zero_lt_one
  | cons x L ih =>
    simp only [List.length_cons] at hc
    obtain ⟨p,hp,he⟩ := ha x (by simp) F (Subset.refl _) hf
    rw [degree_at hb hs hf (by omega) he]
    refine sum_pos (fun i hi => ?_) (link_nonempty hb hf (by omega))
    obtain ⟨hne,hv⟩ := G.mem_link.mp hi
    exact mul_pos (hp i hne) (ih hv (by rw [card_insert_of_notMem hne];omega)
      (fun a h D hd hv => ha a (List.mem_cons_of_mem _ h) D ((subset_insert ..).trans hd) hv))

end TopComb.Network
