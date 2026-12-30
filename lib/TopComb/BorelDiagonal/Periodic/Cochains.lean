module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Periodic cochains on pairs of faces

A cochain is a function `Finset V → Finset V → ZMod 2` on pairs of faces of a simplex with vertex
set `V`. The product coboundary `delta` removes one vertex from either face,
`norm f s t = f s t + f t s` is the symmetrization, and a cochain is relative if it vanishes on
disjoint pairs. A periodic sequence `u 0, …, u d` of relative cochains satisfies `delta (u 0) = 0`
and `delta (u (i + 1)) = norm (u i)`; these are the cocycle equations of an equivariant (Borel)
class of the deleted product.

*  `TopComb.BorelDiagonal.fixed_zero_of_periodic`: on the full simplex with `d + 2` vertices, a
  periodic sequence of length `d` vanishes at every diagonal vertex pair `({v}, {v})`;
*  `TopComb.BorelDiagonal.no_full_simplex_of_diagonalData`: if the faces `T` of a target carry a
  periodic sequence with value `1` at every vertex pair, then no almost-disjoint augmented chain map
  from the full simplex with `d + 2` vertices is supported on `T`.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal

/-- The coefficient field `ZMod 2`. -/
abbrev F := ZMod 2
variable {V : Type*} [DecidableEq V]

/-- Mod-two cochains on pairs of faces: functions of two finite sets of vertices. -/
abbrev Cochain (V : Type*) := Finset V → Finset V → F

/-- The augmented product coboundary; ordinary relative cochains vanish when
either face is empty (because their supports are disjoint). -/
def delta (f : Cochain V) : Cochain V := fun s t =>
  (∑ x ∈ s, f (s.erase x) t) + ∑ y ∈ t, f s (t.erase y)

/-- The symmetrization `f s t + f t s` of a cochain on pairs of faces. -/
def norm (f : Cochain V) : Cochain V := fun s t => f s t + f t s

/-- A cochain is relative if it vanishes on all pairs of disjoint faces. -/
def Relative (f : Cochain V) : Prop :=
  ∀ s t, Disjoint s t → f s t = 0

omit [DecidableEq V] in
theorem relative_norm {f : Cochain V} (h : Relative f) : Relative (norm f) := by
  intro s t hst
  simp [norm,h _ _ hst,h _ _ hst.symm]

/-- Full sum over partitions of B, with a common vertex v in both factors. -/
def splitEval (f : Cochain V) (v : V) (B : Finset V) : F :=
  ∑ L ∈ B.powerset, f (insert v L) (insert v (B \ L))

/-- Half sum: put an additional distinguished label a in the left factor. -/
def halfEval (f : Cochain V) (v a : V) (B : Finset V) : F :=
  ∑ L ∈ B.powerset, f (insert v (insert a L)) (insert v (B \ L))

theorem sum_self_zmod2 (x : F) : x + x = 0 := by
  rw [← two_mul]
  rw [show (2 : F) = 0 by decide, zero_mul]

theorem erase_partition_left (f : Cochain V) (v a : V) (B : Finset V) :
    (∑ L ∈ B.powerset, ∑ x ∈ L,
      f (insert v (insert a (L.erase x))) (insert v (B \ L))) =
    ∑ L ∈ B.powerset, ∑ x ∈ B \ L,
      f (insert v (insert a L)) (insert v ((B \ L).erase x)) := by
  classical
  -- transpose the two sums to compare each fixed deleted label
  have h1 : (∑ L ∈ B.powerset, ∑ x ∈ L,
      f (insert v (insert a (L.erase x))) (insert v (B \ L))) =
      ∑ x ∈ B, ∑ L ∈ B.powerset.filter (fun L => x ∈ L),
      f (insert v (insert a (L.erase x))) (insert v (B \ L)) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro L hL
    rw [← sum_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun hx=>⟨mem_powerset.mp hL hx,hx⟩,And.right⟩
  have h2 : (∑ L ∈ B.powerset, ∑ x ∈ B \ L,
      f (insert v (insert a L)) (insert v ((B \ L).erase x))) =
      ∑ x ∈ B, ∑ L ∈ B.powerset.filter (fun L => x ∉ L),
      f (insert v (insert a L)) (insert v ((B \ L).erase x)) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro L hL
    rw [← sum_filter]
    congr 1
    ext x
    simp
  rw [h1,h2]
  apply sum_congr rfl
  intro x hx
  refine sum_nbij' (fun L => L.erase x) (insert x) ?_ ?_ ?_ ?_ ?_
  · intro L hL
    exact mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _ |>.trans (mem_powerset.mp
        (mem_filter.mp hL).1)),
      notMem_erase _ _⟩
  · intro L hL
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,mem_insert_self _ _⟩
    apply insert_subset hx
    exact mem_powerset.mp (mem_filter.mp hL).1
  · intro L hL
    exact insert_erase (mem_filter.mp hL).2
  · intro L hL
    exact erase_insert (mem_filter.mp hL).2
  · intro L hL
    congr 2
    ext y
    by_cases hy : y=x
    · subst y
      simp [(mem_filter.mp hL).2]
    · simp [hy]

theorem halfEval_delta (f : Cochain V) (hf : Relative f) (v a : V) (B : Finset V)
    (hv : v ∉ B) (ha : a ∉ B) (hva : v ≠ a) :
    halfEval (delta f) v a B = splitEval f v B := by
  classical
  unfold halfEval splitEval
  have hterm (L : Finset V) (hL : L ∈ B.powerset) :
      delta f (insert v (insert a L)) (insert v (B \ L)) =
        f (insert v L) (insert v (B \ L)) +
          (∑ x ∈ L, f (insert v (insert a (L.erase x))) (insert v (B \ L))) +
          ∑ y ∈ B \ L, f (insert v (insert a L)) (insert v ((B \ L).erase y)) := by
    have hl := mem_powerset.mp hL
    have hvl := fun h : v ∈ L => hv (hl h)
    have hal := fun h : a ∈ L => ha (hl h)
    have hvbl := fun h : v ∈ B \ L => hv (mem_sdiff.mp h).1
    have hval : v ∉ insert a L := by simp [hva,show v ∉ L from hvl]
    have hleft : Disjoint (insert a L) (insert v (B \ L)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases mem_insert.mp hx with rfl | hx
      · rcases mem_insert.mp hy with h | h
        · exact hva h.symm
        · exact ha (mem_sdiff.mp h).1
      · rcases mem_insert.mp hy with rfl | hy
        · exact hvl hx
        · exact (mem_sdiff.mp hy).2 hx
    have hright : Disjoint (insert v (insert a L)) (B \ L) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases mem_insert.mp hx with rfl | hx
      · exact hvbl hy
      · rcases mem_insert.mp hx with rfl | hx
        · exact ha (mem_sdiff.mp hy).1
        · exact (mem_sdiff.mp hy).2 hx
    unfold delta
    rw [sum_insert hval,erase_insert hval,hf _ _ hleft,zero_add,
      sum_insert hal,erase_insert_of_ne hva,erase_insert hal,
      sum_insert hvbl,erase_insert hvbl,hf _ _ hright,zero_add]
    have hsumL : (∑ x ∈ L, f ((insert v (insert a L)).erase x) (insert v (B \ L))) =
        ∑ x ∈ L, f (insert v (insert a (L.erase x))) (insert v (B \ L)) := by
      apply sum_congr rfl
      intro x hx
      have hvx : v ≠ x := fun h => hvl (h ▸ hx)
      have hax : a ≠ x := fun h => hal (h ▸ hx)
      rw [erase_insert_of_ne hvx,erase_insert_of_ne hax]
    have hsumR : (∑ y ∈ B \ L, f (insert v (insert a L)) ((insert v (B \ L)).erase y)) =
        ∑ y ∈ B \ L, f (insert v (insert a L)) (insert v ((B \ L).erase y)) := by
      apply sum_congr rfl
      intro y hy
      have hvy : v ≠ y := fun h => hvbl (h ▸ hy)
      rw [erase_insert_of_ne hvy]
    rw [hsumL,hsumR]
  rw [Finset.sum_congr rfl hterm]
  rw [sum_add_distrib,sum_add_distrib,erase_partition_left]
  rw [add_assoc,sum_self_zmod2,add_zero]

theorem splitEval_insert (f : Cochain V) (v a : V) (B : Finset V)
    (ha : a ∉ B) :
    splitEval f v (insert a B) = halfEval (norm f) v a B := by
  classical
  unfold splitEval halfEval norm
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [sum_add_distrib]
      have h1 : (∑ L ∈ B.powerset,
          f (insert v L) (insert v (insert a B \ L))) =
          ∑ L ∈ B.powerset, f (insert v (B \ L)) (insert v (insert a L)) := by
        refine sum_nbij' (fun L => B \ L) (fun L => B \ L) ?_ ?_ ?_ ?_ ?_
        · intro L hL
          exact mem_powerset.mpr sdiff_subset
        · intro L hL
          exact mem_powerset.mpr sdiff_subset
        · intro L hL
          exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hL)
        · intro L hL
          exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hL)
        · intro L hL
          have hl := mem_powerset.mp hL
          rw [Finset.sdiff_sdiff_eq_self hl]
          congr 1
          ext x
          by_cases hx : x = v
          · subst x; simp
          · by_cases hx' : x = a
            · subst x
              simp [hx,show a ∉ L from fun h => ha (hl h)]
            · simp [hx,hx']
      have h2 : (∑ L ∈ B.powerset,
          f (insert v (insert a L)) (insert v (insert a B \ insert a L))) =
          ∑ L ∈ B.powerset, f (insert v (insert a L)) (insert v (B \ L)) := by
        apply sum_congr rfl
        intro L hL
        congr 1
        rw [insert_sdiff_insert,sdiff_insert_of_notMem ha]
      rw [h1,h2,add_comm]
    · intro L hL M hM h
      have hl := fun h' : a ∈ L => ha (mem_powerset.mp hL h')
      have hm := fun h' : a ∈ M => ha (mem_powerset.mp hM h')
      simpa [erase_insert hl,erase_insert hm] using congrArg (fun s : Finset V => s.erase a) h
  · apply Finset.disjoint_left.mpr
    intro L hL hL'
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hL'
    exact ha (mem_powerset.mp hL (mem_insert_self _ _))

/-- A finite sequence of relative cochains satisfying the periodic Borel
cocycle equations. Degree restrictions are not needed for the certificate;
they will be used when constructing the sequence on a target. -/
def Periodic (u : ℕ → Cochain V) (d : ℕ) : Prop :=
  (∀ i ≤ d, Relative (u i)) ∧ delta (u 0) = 0 ∧
    ∀ i < d, delta (u (i+1)) = norm (u i)

theorem splitEval_iterate (u : ℕ → Cochain V) (d : ℕ)
    (hu : Periodic u d) (v : V) (B : Finset V) (hv : v ∉ B)
    (i : ℕ) (hi : i+B.card ≤ d) :
    splitEval (u i) v B = u (i+B.card) {v} {v} := by
  classical
  induction B using Finset.induction_on generalizing i with
  | empty => simp [splitEval]
  | insert a B ha ih =>
    have hv' : v ∉ B := fun h => hv (mem_insert_of_mem h)
    have hva : v ≠ a := fun h => hv (h ▸ mem_insert_self v B)
    have hi' : i+1+B.card ≤ d := by rw [card_insert_of_notMem ha] at hi; omega
    rw [splitEval_insert (u i) v a B ha, ← hu.2.2 i (by omega),
      halfEval_delta (u (i+1)) (hu.1 _ (by omega)) v a B hv' ha hva,ih hv' (i+1) hi',
      card_insert_of_notMem ha]
    congr 1
    omega

theorem splitEval_zero (u : ℕ → Cochain V) (d : ℕ) (hu : Periodic u d)
    (v a : V) (B : Finset V) (hv : v ∉ B) (ha : a ∉ B) (hva : v ≠ a) :
    splitEval (u 0) v B = 0 := by
  rw [← halfEval_delta (u 0) (hu.1 0 (Nat.zero_le d)) v a B hv ha hva,hu.2.1]
  simp [halfEval]

/-- Universal simplex certificate: a relative periodic cocycle of length d
on the full (d+1)-simplex necessarily evaluates to zero at a fixed vertex.
The proof uses only the two partition identities, with no spectral sequence. -/
theorem fixed_zero_of_periodic (u : ℕ → Cochain V) (d : ℕ)
    (hu : Periodic u d) (v a : V) (B : Finset V) (hv : v ∉ B)
    (ha : a ∉ B) (hva : v ≠ a) (hcard : B.card=d) :
    u d {v} {v} = 0 := by
  have h := splitEval_iterate u d hu v B hv 0 (by simp [hcard])
  rw [zero_add,hcard,splitEval_zero u d hu v a B hv ha hva] at h
  exact h.symm

section ChainPullback

open Finsupp
/-- Mod-two chains of finite sets of vertices. -/
abbrev Chains (V : Type*) := Finset V →₀ F

/-- The elementary chain of a finite set. -/
def e (s : Finset V) : Chains V := Finsupp.single s 1

/-- The augmented mod-two boundary: the sum of the faces obtained by deleting one vertex. -/
def chainBd : Chains V →ₗ[F] Chains V :=
  Finsupp.linearCombination F (fun s => ∑ x ∈ s, e (s.erase x))

@[simp] theorem chainBd_e (s : Finset V) :
    chainBd (e s) = ∑ x ∈ s, e (s.erase x) := by simp [chainBd,e]

/-- The bilinear evaluation of a cochain on pairs of faces at a pair of chains. -/
def linEval (f : Cochain V) : Chains V →ₗ[F] Chains V →ₗ[F] F :=
  Finsupp.linearCombination F (fun s => Finsupp.linearCombination F (fun t => f s t))

omit [DecidableEq V] in
@[simp] theorem linEval_e (f : Cochain V) (s t : Finset V) :
    linEval f (e s) (e t) = f s t := by simp [linEval,e]

omit [DecidableEq V] in
theorem linEval_expand (f : Cochain V) (x y : Chains V) :
    linEval f x y = ∑ s ∈ x.support, ∑ t ∈ y.support, x s * y t * f s t := by
  classical
  conv_lhs => rw [← Finsupp.sum_single x]
  simp only [Finsupp.sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← smul_single_one,map_smul,LinearMap.smul_apply]
  change x s * linEval f (e s) y = _
  conv_lhs => rw [← Finsupp.sum_single y,Finsupp.sum,map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← smul_single_one,map_smul,← e,linEval_e,smul_eq_mul]
  ring

theorem linEval_delta (f : Cochain V) (x y : Chains V) :
    linEval (delta f) x y = linEval f (chainBd x) y + linEval f x (chainBd y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add,LinearMap.add_apply,hx,hx']; abel
  | single s r =>
    rw [← smul_single_one,← e,map_smul,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.smul_apply,← smul_add]
    congr 1
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add,hy,hy']; abel
    | single t r' =>
      rw [← smul_single_one,← e,map_smul,map_smul,map_smul,map_smul,← smul_add]
      congr 1
      rw [linEval_e,delta,chainBd_e,chainBd_e,map_sum,map_sum,LinearMap.sum_apply]
      simp only [linEval_e]

omit [DecidableEq V] in
theorem linEval_norm (f : Cochain V) (x y : Chains V) :
    linEval (norm f) x y = linEval f x y + linEval f y x := by
  rw [linEval_expand,linEval_expand,linEval_expand,Finset.sum_comm (s:=y.support) (t:=x.support)]
  simp_rw [norm,mul_add,sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  ring

omit [DecidableEq V] in
theorem linEval_zero_of (f : Cochain V) (x y : Chains V)
    (h : ∀ s ∈ x.support, ∀ t ∈ y.support, f s t = 0) : linEval f x y = 0 := by
  rw [linEval_expand]
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro t ht
  rw [h s hs t ht,mul_zero]

variable {W : Type*} [DecidableEq W]

/-- The pullback of a cochain on pairs of faces along a linear map of chains. -/
def pullback (a : Chains V →ₗ[F] Chains W) (f : Cochain W) : Cochain V :=
  fun s t => linEval f (a (e s)) (a (e t))

/-- A linear map of chains commuting with the boundary. -/
def IsChainMap (a : Chains V →ₗ[F] Chains W) : Prop :=
  ∀ x, chainBd (a x) = a (chainBd x)

theorem delta_pullback {a : Chains V →ₗ[F] Chains W} (ha : IsChainMap a)
    (f : Cochain W) :
    delta (pullback a f) = pullback a (delta f) := by
  funext s t
  change (∑ x ∈ s, linEval f (a (e (s.erase x))) (a (e t))) +
    (∑ y ∈ t, linEval f (a (e s)) (a (e (t.erase y)))) =
      linEval (delta f) (a (e s)) (a (e t))
  rw [linEval_delta,ha,ha,chainBd_e,chainBd_e,map_sum,map_sum,map_sum,map_sum,LinearMap.sum_apply]

omit [DecidableEq V] [DecidableEq W] in
theorem norm_pullback (a : Chains V →ₗ[F] Chains W) (f : Cochain W) :
    norm (pullback a f) = pullback a (norm f) := by
  funext s t
  simp only [norm,pullback,linEval_norm]

/-- A linear map of chains sending every face to a chain supported on faces of `T`. -/
def SupportedMap (a : Chains V →ₗ[F] Chains W) (T : Set (Finset W)) : Prop :=
  ∀ s : Finset V, ∀ t ∈ (a (e s)).support, t ∈ T

/-- A linear map of chains sending disjoint faces to chains supported on pairwise disjoint faces. -/
def AlmostDisjoint (a : Chains V →ₗ[F] Chains W) : Prop :=
  ∀ s t : Finset V, Disjoint s t → ∀ u ∈ (a (e s)).support,
    ∀ w ∈ (a (e t)).support, Disjoint u w

/-- A linear map of chains sending every vertex to an odd sum of vertices. -/
def AugmentedVertices (a : Chains V →ₗ[F] Chains W) : Prop :=
  ∀ v : V, (∀ t ∈ (a (e {v})).support, t.card=1) ∧
    (∑ t ∈ (a (e {v})).support, a (e {v}) t)=1

/-- A cochain is relative on `T` if it vanishes on all pairs of disjoint faces of `T`. -/
def RelativeOn (T : Set (Finset V)) (f : Cochain V) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, Disjoint s t → f s t = 0

/-- The algebraic diagonal-class data on actual faces of a target. This is
the relative periodic cocycle, not an assumed nonembedding statement. -/
def DiagonalData (T : Set (Finset V)) (u : ℕ → Cochain V) (d : ℕ) : Prop :=
  (∀ i ≤ d, RelativeOn T (u i)) ∧
  (∀ s ∈ T, ∀ t ∈ T, delta (u 0) s t = 0) ∧
  (∀ i < d, ∀ s ∈ T, ∀ t ∈ T, delta (u (i+1)) s t = norm (u i) s t) ∧
  (∀ v : V, {v} ∈ T → u d {v} {v}=1)

omit [DecidableEq V] [DecidableEq W] in
theorem pullback_relative {a : Chains V →ₗ[F] Chains W} {T : Set (Finset W)}
    (hs : SupportedMap a T) (hdis : AlmostDisjoint a)
    {f : Cochain W} (hf : RelativeOn T f) : Relative (pullback a f) := by
  intro s t hst
  exact linEval_zero_of _ _ _ (fun u hu w hw =>
    hf _ (hs s u hu) _ (hs t w hw) (hdis s t hst u hu w hw))

omit [DecidableEq V] [DecidableEq W] in
theorem pullback_eq_on {a : Chains V →ₗ[F] Chains W} {T : Set (Finset W)}
    (hs : SupportedMap a T) {f g : Cochain W}
    (h : ∀ s ∈ T, ∀ t ∈ T, f s t = g s t) : pullback a f = pullback a g := by
  funext s t
  unfold pullback
  rw [linEval_expand,linEval_expand]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro w hw
  rw [h u (hs s u hu) w (hs t w hw)]

theorem pullback_periodic {a : Chains V →ₗ[F] Chains W} {T : Set (Finset W)}
    (ha : IsChainMap a) (hs : SupportedMap a T) (hdis : AlmostDisjoint a)
    {u : ℕ → Cochain W} {d : ℕ} (h : DiagonalData T u d) :
    Periodic (fun i => pullback a (u i)) d := by
  refine ⟨fun i hi => pullback_relative hs hdis (h.1 i hi),?_,?_⟩
  · rw [delta_pullback ha,pullback_eq_on hs (g:=0) (h:=h.2.1)]
    funext s t
    exact linEval_zero_of _ _ _ (fun _ _ _ _ => rfl)
  · intro i hi
    rw [delta_pullback ha,norm_pullback]
    exact pullback_eq_on hs (h.2.2.1 i hi)

omit [DecidableEq V] in
theorem linEval_fixed_odd {T : Set (Finset V)} {f : Cochain V} (hf : RelativeOn T f)
    (hfix : ∀ v : V, {v} ∈ T → f {v} {v}=1) (x : Chains V)
    (hs : ∀ t ∈ x.support, t ∈ T ∧ t.card=1)
    (hodd : ∑ t ∈ x.support, x t = 1) :
    linEval f x x = 1 := by
  rw [linEval_expand]
  have hsum (s : Finset V) (hS : s ∈ x.support) :
      (∑ t ∈ x.support, x s * x t * f s t) = x s := by
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (hs s hS).2
    rw [Finset.sum_eq_single {v}]
    · rw [hfix v (hs _ hS).1,mul_one]
      have hxs : x {v} = 1 := by
        have hne := Finsupp.mem_support_iff.mp hS
        apply ZMod.val_injective 2
        have hlt := ZMod.val_lt (x {v})
        have hz : (x {v}).val ≠ 0 := fun h => hne ((ZMod.val_eq_zero _).mp h)
        rw [ZMod.val_one]
        omega
      rw [hxs,mul_one]
    · intro t ht hne
      obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (hs t ht).2
      have hd : Disjoint ({v} : Finset V) {w} := by
        rw [Finset.disjoint_singleton_left]
        intro h
        exact hne (by simp_all)
      rw [hf _ (hs _ hS).1 _ (hs _ ht).1 hd,mul_zero]
    · exact fun h => (h hS).elim
  rw [Finset.sum_congr rfl hsum,hodd]

/-- Algebraic obstruction with a target whose *actual face cochains* carry
a relative periodic diagonal class. The source is the full simplex on the
given finite vertex type. -/
theorem no_full_simplex_of_diagonalData {a : Chains V →ₗ[F] Chains W}
    {T : Set (Finset W)} (ha : IsChainMap a) (hs : SupportedMap a T)
    (hdis : AlmostDisjoint a) (haug : AugmentedVertices a)
    {u : ℕ → Cochain W} {d : ℕ} (h : DiagonalData T u d)
    (v a₀ : V) (B : Finset V) (hv : v ∉ B) (ha₀ : a₀ ∉ B) (hva : v ≠ a₀)
    (hcard : B.card=d) : False := by
  have hper := pullback_periodic ha hs hdis h
  have h0 := fixed_zero_of_periodic _ d hper v a₀ B hv ha₀ hva hcard
  have h1 := linEval_fixed_odd (h.1 d le_rfl) h.2.2.2 (a (e {v}))
    (fun t ht => ⟨hs _ t ht,(haug v).1 t ht⟩) (haug v).2
  exact one_ne_zero (h1.symm.trans h0)

end ChainPullback

end TopComb.BorelDiagonal
