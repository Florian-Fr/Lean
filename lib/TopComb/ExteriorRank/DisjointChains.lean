module

public import TopComb.Simplicial.OrientedChains
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic

@[expose] public section

/-!
# Disjoint chains

Chains on finite subsets of a linearly ordered type `α` with coefficients in a field `F`, as
functions `Finset α → F` (`Chains F α`), and pair chains `Finset α → Finset α → F`
(`PairChains F α`) with the two commuting boundaries `horizontal` and `vertical`.

* `staircase_joint_fill`, `staircase_kernel_primitive`: joint exactness in a bounded
  first-quadrant commuting bicomplex of subgroups of one ambient group.
* `DegreeExact S n`: augmented exactness of the chains on `S` in cardinality degree `n`.
* `disjoint_joint_boundary`: a pair chain supported on disjoint pairs of faces of `S` and closed
  under both boundaries is a double boundary, if the deletions of `S` are exact in the relevant
  degrees.
* `disjoint_boundary_expansion`: under the same hypotheses the double boundary expands as a sum
  of products of face boundaries with coefficients on disjoint face pairs.
-/

namespace TopComb.ExteriorRank
section Staircase
variable {M : Type*} [AddCommGroup M]

/-- Joint exactness in a bounded first-quadrant commuting bicomplex.
All chain groups are subgroups of one ambient group; this avoids transport
between differently indexed graded components. -/
theorem staircase_joint_fill
    (V : ℕ → ℕ → AddSubgroup M) (dx dy : M →+ M)
    (dx₂ : ∀ z, dx (dx z) = 0) (dy₂ : ∀ z, dy (dy z) = 0)
    (comm : ∀ z, dx (dy z) = dy (dx z))
    (dx_mem : ∀ p q z, z ∈ V (p+1) q → dx z ∈ V p q)
    (dy_mem : ∀ p q z, z ∈ V p (q+1) → dy z ∈ V p q)
    (dy_zero : ∀ p z, z ∈ V p 0 → dy z = 0)
    (N Q : ℕ)
    (hx : ∀ p q, p+q ≤ N → q ≤ Q → ∀ z, z ∈ V p q →
      dx z = 0 → ∃ a ∈ V (p+1) q, dx a = z)
    (hy : ∀ p q, p+q ≤ N+1 → q ≤ Q → ∀ z, z ∈ V p q →
      dy z = 0 → ∃ a ∈ V p (q+1), dy a = z) :
    ∀ q p, p+q ≤ N → q ≤ Q → ∀ z, z ∈ V p q →
      dx z = 0 → dy z = 0 → ∃ b ∈ V (p+1) (q+1), dx (dy b) = z := by
  intro q
  induction q with
  | zero =>
    intro p hpq hq z hz hdx _
    obtain ⟨a,ha,hda⟩ := hx p 0 hpq hq z hz hdx
    obtain ⟨b,hb,hdb⟩ := hy (p+1) 0 (by omega) hq a ha (dy_zero _ a ha)
    exact ⟨b,hb,by rw [hdb,hda]⟩
  | succ q ih =>
    intro p hpq hq z hz hdx hdy
    obtain ⟨a,ha,hda⟩ := hx p (q+1) hpq hq z hz hdx
    obtain ⟨b',hb',hdb'⟩ := ih (p+1) (by omega) (by omega) (dy a)
      (dy_mem _ _ _ ha) (by rw [comm,hda,hdy]) (dy₂ _)
    let a' := a - dx b'
    have ha' : a' ∈ V (p+1) (q+1) := (V _ _).sub_mem ha (dx_mem _ _ _ hb')
    have hya' : dy a' = 0 := by
      simp only [a',map_sub,← comm b',hdb',sub_self]
    have hxa' : dx a' = z := by
      simp only [a',map_sub,dx₂,hda,sub_zero]
    obtain ⟨b,hb,hdb⟩ := hy (p+1) (q+1) (by omega) hq a' ha' hya'
    exact ⟨b,hb,by rw [hdb,hxa']⟩

/-- A primitive can itself be chosen in the kernel of the second differential. -/
theorem staircase_kernel_primitive
    (V : ℕ → ℕ → AddSubgroup M) (dx dy : M →+ M)
    (dx₂ : ∀ z, dx (dx z) = 0) (dy₂ : ∀ z, dy (dy z) = 0)
    (comm : ∀ z, dx (dy z) = dy (dx z))
    (dx_mem : ∀ p q z, z ∈ V (p+1) q → dx z ∈ V p q)
    (dy_mem : ∀ p q z, z ∈ V p (q+1) → dy z ∈ V p q)
    (dy_zero : ∀ p z, z ∈ V p 0 → dy z = 0)
    (N Q : ℕ)
    (hx : ∀ p q, p+q ≤ N → q ≤ Q → ∀ z, z ∈ V p q →
      dx z = 0 → ∃ a ∈ V (p+1) q, dx a = z)
    (hy : ∀ p q, p+q ≤ N+1 → q ≤ Q → ∀ z, z ∈ V p q →
      dy z = 0 → ∃ a ∈ V p (q+1), dy a = z)
    (q p : ℕ) (hpq : p+q≤N) (hq : q≤Q)
    (z : M) (hz : z ∈ V p q) (hdx : dx z = 0) (hdy : dy z = 0) :
    ∃ a ∈ V (p+1) q, dx a = z ∧ dy a = 0 := by
  obtain ⟨b,hb,hdb⟩ := staircase_joint_fill V dx dy dx₂ dy₂ comm
    dx_mem dy_mem dy_zero N Q hx hy q p hpq hq z hz hdx hdy
  exact ⟨dy b,dy_mem _ _ _ hb,hdb,dy₂ _⟩
end Staircase
end TopComb.ExteriorRank


noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
namespace TopComb.ExteriorRank

variable {F α : Type*} [Field F] [Fintype α] [LinearOrder α]
/-- Chains with coefficients in `F` on finite subsets of `α`, as functions. -/
abbrev Chains (F α : Type*) := Finset α → F
/-- Pair chains: functions on ordered pairs of finite subsets of `α`. -/
abbrev PairChains (F α : Type*) := Finset α → Finset α → F

/-- Finite set-indexed chains as a function space. -/
def chainEquiv : (Finset α →₀ F) ≃ₗ[F] Chains F α :=
  Finsupp.linearEquivFunOnFinite F F (Finset α)

/-- The simplicial boundary on function chains, transported along `chainEquiv`. -/
def functionBd : Chains F α →ₗ[F] Chains F α :=
  (chainEquiv (F:=F) (α:=α)).toLinearMap.comp
    ((bd F).comp (chainEquiv (F:=F) (α:=α)).symm.toLinearMap)

omit [LinearOrder α] in
lemma chainEquiv_apply (z : Finset α →₀ F) (s : Finset α) :
    chainEquiv z s = z s := rfl

omit [LinearOrder α] in
lemma chainEquiv_symm_apply (z : Chains F α) (s : Finset α) :
    (chainEquiv.symm z : Finset α →₀ F) s = z s := by
  change ((chainEquiv (F:=F) (α:=α)) ((chainEquiv (F:=F) (α:=α)).symm z)) s = z s
  rw [LinearEquiv.apply_symm_apply]

lemma functionBd_apply (z : Chains F α) (s : Finset α) :
    functionBd z s = ∑ t : Finset α, z t * bdFace F t s := by
  let y := (chainEquiv (F:=F) (α:=α)).symm z
  have h : bd F y = ∑ t : Finset α, y t • bdFace F t := by
    change Finsupp.linearCombination F (bdFace F) y = _
    rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype]
    intro t
    simp
  change bd F y s = _
  rw [h]
  change (Finsupp.lapply s : (Finset α →₀ F) →ₗ[F] F) (∑ t : Finset α, y t • bdFace F t) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [y,chainEquiv_symm_apply]

lemma functionBd_squared (z : Chains F α) :
    functionBd (functionBd z) = 0 := by
  unfold functionBd
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [bd_bd,map_zero]

/-- `z` is supported on faces of `S` with `n` vertices. -/
def chainDegree (S : Set (Finset α)) (n : ℕ) (z : Chains F α) : Prop :=
  ∀ s, z s ≠ 0 → s ∈ S ∧ s.card = n

omit [LinearOrder α] in
lemma chainDegree_iff (S : Set (Finset α)) (n : ℕ) (z : Chains F α) :
    chainDegree S n z ↔ supp F S n (chainEquiv.symm z) := by
  rw [supp_iff]
  simp only [chainDegree,chainEquiv_symm_apply]

lemma functionBd_degree (S : Set (Finset α))
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (n : ℕ) (z : Chains F α)
    (hz : chainDegree S (n+1) z) : chainDegree S n (functionBd z) := by
  rw [chainDegree_iff] at hz ⊢
  change supp F S n (chainEquiv.symm (chainEquiv (bd F (chainEquiv.symm z))))
  rw [LinearEquiv.symm_apply_apply]
  exact supp_bd F hS hz

lemma functionBd_degree_zero (S : Set (Finset α)) (z : Chains F α)
    (hz : chainDegree S 0 z) : functionBd z = 0 := by
  funext s
  rw [functionBd_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : z t = 0
  · simp [ht]
  · have ht' : t=∅ := Finset.card_eq_zero.mp (hz _ ht).2
    simp [ht',bdFace]

/-- Both augmented boundaries act on actual disjoint-support pair chains. -/
def horizontal : PairChains F α →+ PairChains F α where
  toFun z s t := functionBd (fun a => z a t) s
  map_zero' := by funext s t; change functionBd (0:Chains F α) s=0; simp
  map_add' z w := by
    funext s t
    change functionBd ((fun a => z a t)+(fun a => w a t)) s = _
    rw [map_add]; rfl

/-- The boundary in the second variable of a pair chain. -/
def vertical : PairChains F α →+ PairChains F α where
  toFun z s t := functionBd (z s) t
  map_zero' := by funext s t; change functionBd (0:Chains F α) t=0; simp
  map_add' z w := by
    funext s t
    change functionBd (z s+w s) t = _
    rw [map_add]; rfl

lemma horizontal_apply (z : PairChains F α) (s t : Finset α) :
    horizontal z s t = ∑ a : Finset α, z a t * bdFace F a s :=
  functionBd_apply _ _

lemma vertical_apply (z : PairChains F α) (s t : Finset α) :
    vertical z s t = ∑ b : Finset α, z s b * bdFace F b t :=
  functionBd_apply _ _

lemma horizontal_squared (z : PairChains F α) : horizontal (horizontal z) = 0 := by
  funext s t
  exact congrFun (functionBd_squared (fun a => z a t)) s

lemma vertical_squared (z : PairChains F α) : vertical (vertical z) = 0 := by
  funext s t
  exact congrFun (functionBd_squared (z s)) t

lemma horizontal_vertical_commute (z : PairChains F α) :
    horizontal (vertical z) = vertical (horizontal z) := by
  funext s t
  simp only [horizontal_apply,vertical_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The actual finite subgroup with disjoint supported pairs of faces. -/
def disjointDegree (S : Set (Finset α)) (p q : ℕ) : AddSubgroup (PairChains F α) where
  carrier := {z | ∀ s t, z s t ≠ 0 →
    s ∈ S ∧ t ∈ S ∧ s.card = p ∧ t.card = q ∧ Disjoint s t}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw s t hn
    by_cases h : z s t = 0
    · apply hw s t
      intro h'
      exact hn (by simp [h,h'])
    · exact hz s t h
  neg_mem' := by
    intro z hz s t hn
    exact hz s t (by intro h; exact hn (by simp [h]))

omit [Fintype α] [LinearOrder α] in
lemma mem_disjointDegree (S : Set (Finset α)) (p q : ℕ) (z : PairChains F α) :
    z ∈ disjointDegree S p q ↔ ∀ s t, z s t ≠ 0 →
    s ∈ S ∧ t ∈ S ∧ s.card = p ∧ t.card = q ∧ Disjoint s t := Iff.rfl

/-- Delete all faces intersecting a fixed face. -/
def deletion (S : Set (Finset α)) (Q : Finset α) : Set (Finset α) :=
  {s | s ∈ S ∧ Disjoint s Q}

omit [Fintype α] [LinearOrder α] in
lemma deletion_down (S : Set (Finset α)) (Q : Finset α)
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) :
    ∀ s ∈ deletion S Q, ∀ t ⊆ s, t ∈ deletion S Q :=
  fun s hs t ht => ⟨hS s hs.1 t ht, Finset.disjoint_of_subset_left ht hs.2⟩

lemma horizontal_mem (S : Set (Finset α)) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (p q : ℕ) (z : PairChains F α) (hz : z ∈ disjointDegree S (p+1) q) :
    horizontal z ∈ disjointDegree S p q := by
  intro s t hn
  have hslice : chainDegree (deletion S t) (p+1) (fun a => z a t) := by
    intro a ha
    obtain ⟨h1,_,h3,_,h5⟩ := hz a t ha
    exact ⟨⟨h1,h5⟩,h3⟩
  have hs : (s ∈ deletion S t) ∧ s.card=p :=
    functionBd_degree _ (deletion_down S t hS) _ _ hslice s hn
  have ht : t ∈ S ∧ t.card=q := by
    by_contra h
    have hz' : (fun a => z a t) = 0 := by
      funext a
      by_contra hn'
      exact h ⟨(hz a t hn').2.1,(hz a t hn').2.2.2.1⟩
    exact hn (by change functionBd (fun a => z a t) s=0; rw [hz']; simp)
  exact ⟨hs.1.1,ht.1,hs.2,ht.2,hs.1.2⟩

lemma vertical_mem (S : Set (Finset α)) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (p q : ℕ) (z : PairChains F α) (hz : z ∈ disjointDegree S p (q+1)) :
    vertical z ∈ disjointDegree S p q := by
  intro s t hn
  have hslice : chainDegree (deletion S s) (q+1) (z s) := by
    intro a ha
    obtain ⟨_,h2,_,h4,h5⟩ := hz s a ha
    exact ⟨⟨h2,h5.symm⟩,h4⟩
  have ht : (t ∈ deletion S s) ∧ t.card=q :=
    functionBd_degree _ (deletion_down S s hS) _ _ hslice t hn
  have hs : s ∈ S ∧ s.card=p := by
    by_contra h
    have hz' : z s = 0 := by
      funext a
      by_contra hn'
      exact h ⟨(hz s a hn').1,(hz s a hn').2.2.1⟩
    exact hn (by change functionBd (z s) t=0; rw [hz']; simp)
  exact ⟨hs.1,ht.1.1,hs.2,ht.2,ht.1.2.symm⟩

lemma vertical_degree_zero (S : Set (Finset α)) (p : ℕ) (z : PairChains F α)
    (hz : z ∈ disjointDegree S p 0) : vertical z = 0 := by
  funext s t
  have hc : chainDegree S 0 (z s) := fun a ha => ⟨(hz s a ha).2.1,(hz s a ha).2.2.2.1⟩
  exact congrFun (functionBd_degree_zero S _ hc) t

/-- Augmented exactness in the indicated cardinality degree. -/
def DegreeExact (S : Set (Finset α)) (p : ℕ) : Prop :=
  ∀ z : Chains F α, chainDegree S p z → functionBd z=0 →
    ∃ a : Chains F α, chainDegree S (p+1) a ∧ functionBd a=z

omit [Fintype α] [LinearOrder α] in
lemma chainDegree_zero (S : Set (Finset α)) (p : ℕ) :
    chainDegree S p (0 : Chains F α) := by intro s hs; exact False.elim (hs rfl)

lemma horizontal_exact (S : Set (Finset α)) (p q : ℕ)
    (h : ∀ t ∈ S, t.card = q → DegreeExact (F:=F) (deletion S t) p)
    (z : PairChains F α) (hz : z ∈ disjointDegree S p q) (hb : horizontal z = 0) :
    ∃ a ∈ disjointDegree S (p+1) q, horizontal a = z := by
  classical
  have H (t : Finset α) : ∃ a : Chains F α,
      (t ∈ S ∧ t.card=q → chainDegree (deletion S t) (p+1) a) ∧
      (¬ (t ∈ S ∧ t.card=q) → a=0) ∧ functionBd a=(fun s => z s t) := by
    by_cases ht : t ∈ S ∧ t.card=q
    · have hc : chainDegree (deletion S t) p (fun s => z s t) := by
        intro s hs
        obtain ⟨h1,_,h3,_,h5⟩ := hz s t hs
        exact ⟨⟨h1,h5⟩,h3⟩
      have hbd : functionBd (fun s => z s t)=0 := by
        funext s
        exact congrFun (congrFun hb s) t
      obtain ⟨a,ha,he⟩ := h t ht.1 ht.2 _ hc hbd
      exact ⟨a,fun _ => ha,fun hn => False.elim (hn ht),he⟩
    · have he : (fun s => z s t)=0 := by
        funext s
        by_contra hn
        exact ht ⟨(hz s t hn).2.1,(hz s t hn).2.2.2.1⟩
      exact ⟨0,fun _ => chainDegree_zero _ _,fun _ => rfl,by rw [he,map_zero]⟩
  choose a ha hzero he using H
  refine ⟨fun s t => a t s,?_,?_⟩
  · intro s t hst
    have ht : t ∈ S ∧ t.card=q := by
      by_contra hn
      exact hst (congrFun (hzero t hn) s)
    obtain ⟨hs,hc⟩ := ha t ht s hst
    exact ⟨hs.1,ht.1,hc,ht.2,hs.2⟩
  · funext s t
    exact congrFun (he t) s

lemma vertical_exact (S : Set (Finset α)) (p q : ℕ)
    (h : ∀ s ∈ S, s.card = p → DegreeExact (F:=F) (deletion S s) q)
    (z : PairChains F α) (hz : z ∈ disjointDegree S p q) (hb : vertical z = 0) :
    ∃ a ∈ disjointDegree S p (q+1), vertical a = z := by
  classical
  have H (s : Finset α) : ∃ a : Chains F α,
      (s ∈ S ∧ s.card=p → chainDegree (deletion S s) (q+1) a) ∧
      (¬ (s ∈ S ∧ s.card=p) → a=0) ∧ functionBd a=(z s) := by
    by_cases hs : s ∈ S ∧ s.card=p
    · have hc : chainDegree (deletion S s) q (z s) := by
        intro t ht
        obtain ⟨_,h2,_,h4,h5⟩ := hz s t ht
        exact ⟨⟨h2,h5.symm⟩,h4⟩
      have hbd : functionBd (z s)=0 := congrFun hb s
      obtain ⟨a,ha,he⟩ := h s hs.1 hs.2 _ hc hbd
      exact ⟨a,fun _ => ha,fun hn => False.elim (hn hs),he⟩
    · have he : z s=0 := by
        funext t
        by_contra hn
        exact hs ⟨(hz s t hn).1,(hz s t hn).2.2.1⟩
      exact ⟨0,fun _ => chainDegree_zero _ _,fun _ => rfl,by rw [he,map_zero]⟩
  choose a ha hzero he using H
  refine ⟨a,?_,?_⟩
  · intro s t hst
    have hs : s ∈ S ∧ s.card=p := by
      by_contra hn
      exact hst (congrFun (hzero s hn) t)
    obtain ⟨ht,hc⟩ := ha s hs t hst
    exact ⟨hs.1,ht.1,hs.2,hc,ht.2.symm⟩
  · funext s t
    exact congrFun (he s) t

/-- Actual doubly closed chains supported on disjoint face pairs are double
boundaries, provided the bounded deletions have the specified exactness. -/
theorem disjoint_joint_boundary (S : Set (Finset α))
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ)
    (h : ∀ Q : Finset α, Q ∈ S → Q.card≤2*d+1 →
      ∀ p≤2*d, DegreeExact (F:=F) (deletion S Q) p)
    (z : PairChains F α) (hz : z ∈ disjointDegree S d d)
    (hx : horizontal z = 0) (hy : vertical z = 0) :
    ∃ b ∈ disjointDegree S (d+1) (d+1), horizontal (vertical b) = z := by
  refine staircase_joint_fill (M:=PairChains F α) (disjointDegree (F:=F) S)
    horizontal vertical horizontal_squared vertical_squared horizontal_vertical_commute
    (horizontal_mem S hS) (vertical_mem S hS) (vertical_degree_zero S)
    (2*d) d ?_ ?_ d d (by omega) (by omega) z hz hx hy
  · intro p q hpq hq zz hz hdx
    apply horizontal_exact S p q _ zz hz hdx
    intro t ht hc
    exact h t ht (by omega) p (by omega)
  · intro p q hpq hq zz hz hdy
    apply vertical_exact S p q _ zz hz hdy
    intro t ht hc
    exact h t ht (by omega) q (by omega)

/-- The double boundary expands as products of the two face boundaries,
with coefficients supported on actual disjoint pairs. -/
theorem disjoint_boundary_expansion (S : Set (Finset α))
    (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (d : ℕ)
    (h : ∀ Q : Finset α, Q ∈ S → Q.card≤2*d+1 →
      ∀ p≤2*d, DegreeExact (F:=F) (deletion S Q) p)
    (z : PairChains F α) (hz : z ∈ disjointDegree S d d)
    (hx : horizontal z = 0) (hy : vertical z = 0) :
    ∃ b ∈ disjointDegree S (d+1) (d+1), ∀ s t : Finset α,
      z s t = ∑ A : Finset α, ∑ C : Finset α,
        b A C * bdFace F A s * bdFace F C t := by
  obtain ⟨b,hb,he⟩ := disjoint_joint_boundary S hS d h z hz hx hy
  refine ⟨b,hb,?_⟩
  intro s t
  rw [← he,horizontal_apply]
  simp only [vertical_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro C _
  ring

end TopComb.ExteriorRank
