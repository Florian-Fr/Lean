module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card

/-!
# Chains modulo two in dimension two

Let `V`, `E`, `F` be finite sets of vertices, edges and polygons with incidence relations, such that
each edge has two vertices and each polygon contains two or none of the edges at a vertex. Suppose
that the graph is connected, that each nonempty set of polygons has an edge that lies in an odd
number of its members, and that `|V| + |F| = |E| + 1`. These are the properties of a subdivided
disk.

* `TopComb.ParityChains.ncard_add_ncard_le_iff`: **subcomplexes and their complements.** For a
  nonempty connected subcomplex with `v` vertices, `e` edges and `f` polygons, `v + f ≤ e + 1`, and
  equality holds if and only if each nonempty set of polygons outside of the subcomplex has an edge
  outside of the subcomplex that lies in an odd number of its members.

**Proof.** The space of the cycles modulo two of the subcomplex has dimension `e + 1 - v`. In the
whole complex every cycle is the boundary of exactly one chain of polygons. So `e + 1 - v` is the
dimension of the space of the chains of polygons with boundary in the subcomplex. This space
contains the chains of the subcomplex, and it is equal to their space if and only if the second
condition holds.
-/

@[expose] public section

open Set Module

namespace TopComb.ParityChains

variable {k V E F : Type*} [Field k] [Fintype V] [Fintype E] [Fintype F] {i₁ : V → E → Prop}
  {i₂ : E → F → Prop} {A : Set V} {B : Set E} {C : Set F}

/-- The functions that vanish outside of a set. -/
def supported (k : Type*) [Field k] (B : Set E) : Submodule (k) (E → k) where
  carrier := {x | ∀ e, e ∉ B → x e = 0}
  add_mem' h h' e he := by simp [h e he, h' e he]
  zero_mem' _ _ := rfl
  smul_mem' c x h e he := by simp [h e he]

omit [Fintype E] in
theorem mem_supported {x : E → k} : x ∈ supported k B ↔ ∀ e, e ∉ B → x e = 0 := Iff.rfl

open Classical in
/-- The extension by zero. -/
noncomputable def extension (B : Set E) : (B → k) →ₗ[k] (E → k) where
  toFun x e := if h : e ∈ B then x ⟨e, h⟩ else 0
  map_add' x y := by
    ext e
    by_cases h : e ∈ B <;> simp [h]
  map_smul' c x := by
    ext e
    by_cases h : e ∈ B <;> simp [h]

omit [Fintype E] in
theorem extension_apply (x : B → k) (e : B) : extension B x e = x e := by
  simp [extension]

omit [Fintype E] in
theorem extension_apply_of_notMem (x : B → k) {e : E} (he : e ∉ B) :
    extension B x e = 0 := by
  simp [extension, he]

omit [Fintype E] in
theorem extension_injective : Function.Injective (extension (k := k) B) := fun x y h =>
  funext fun e => by rw [← extension_apply x e, h, extension_apply]

omit [Fintype E] in
theorem range_extension : LinearMap.range (extension (k := k) B) = supported k B := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ e he
    exact extension_apply_of_notMem y he
  · intro h
    refine ⟨fun e => x e, funext fun e => ?_⟩
    by_cases he : e ∈ B
    · exact extension_apply (fun e : B => x e) ⟨e, he⟩
    · rw [extension_apply_of_notMem _ he, h e he]

theorem finrank_supported : finrank (k) (supported k B) = B.ncard := by
  classical
  rw [← range_extension, LinearMap.finrank_range_of_inj extension_injective,
    finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

open Classical in
/-- The boundary map of an incidence relation. -/
noncomputable def boundary (k : Type*) [Field k] (i : V → E → Prop) : (E → k) →ₗ[k] (V → k) :=
  (Matrix.of fun v e => if i v e then (1 : k) else 0).mulVecLin

open Classical in
omit [Fintype V] in
theorem boundary_apply (i : V → E → Prop) (x : E → k) (v : V) :
    boundary k i x v = ∑ e, if i v e then x e else 0 := by
  simp [boundary, Matrix.mulVec, dotProduct]

/-- The cycles of a connected graph over a field of characteristic two. -/
theorem finrank_cycles [CharP k 2] (h₁ : ∀ e ∈ B, ∃ v w, v ≠ w ∧ ∀ x, i₁ x e ↔ x = v ∨ x = w)
    (hB : ∀ v, ∀ e ∈ B, i₁ v e → v ∈ A) (hA : A.Nonempty)
    (hconn : ∀ S : Set V, (∀ e ∈ B, ∀ v w, i₁ v e → i₁ w e → v ∈ S → w ∈ S) →
      ∀ v ∈ A, ∀ w ∈ A, v ∈ S → w ∈ S) :
    finrank (k) ↥(LinearMap.ker (boundary k i₁) ⊓ supported k B) + A.ncard = B.ncard + 1 := by
  classical
  let N : Matrix A B (k) := Matrix.of fun v e => if i₁ v e then 1 else 0
  have hsum (x : B → k) (v : V) : boundary k i₁ (extension B x) v =
      ∑ e : B, if i₁ v e then x e else 0 := by
    rw [boundary_apply]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun e he => ?_)
      fun e => ?_).symm
    · rw [extension_apply_of_notMem x fun h => he ⟨⟨e, h⟩, rfl⟩, ite_self]
    · rw [extension_apply]
  have hN (x : B → k) (v : A) : N.mulVecLin x v = boundary k i₁ (extension B x) v := by
    rw [hsum]
    simp [N, Matrix.mulVec, dotProduct]
  -- the cycles are the kernel of the reduced matrix
  have hker : (LinearMap.ker N.mulVecLin).map (extension B) =
      LinearMap.ker (boundary k i₁) ⊓ supported k B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨funext fun v => ?_, range_extension.le ⟨x, rfl⟩⟩
      by_cases hv : v ∈ A
      · rw [← hN x ⟨v, hv⟩]
        exact congrFun hx _
      · rw [hsum]
        exact Finset.sum_eq_zero fun e _ => ite_eq_right fun h => (hv (hB v e e.2 h)).elim
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := range_extension.ge h2
      exact ⟨x, funext fun v => (hN x v).trans (congrFun h1 v), rfl⟩
  have h2 : finrank (k) (LinearMap.ker N.mulVecLin) =
      finrank (k) ↥(LinearMap.ker (boundary k i₁) ⊓ supported k B) := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective _ extension_injective _).finrank_eq
  -- the kernel of the transposed matrix consists of the constant functions
  obtain ⟨a, ha⟩ := hA
  have hker' : LinearMap.ker N.transpose.mulVecLin = Submodule.span (k) {fun _ => 1} := by
    have hval (g : A → k) (e : B) {v w : V} (hv : v ∈ A) (hw : w ∈ A) (hne : v ≠ w)
        (hvw : ∀ x, i₁ x e ↔ x = v ∨ x = w) :
        N.transpose.mulVecLin g e = g ⟨v, hv⟩ + g ⟨w, hw⟩ := by
      have h3 : N.transpose.mulVecLin g e = ∑ x : A, if i₁ x e then g x else 0 := by
        simp [N, Matrix.mulVec, dotProduct]
      have h4 : (Finset.univ.filter fun x : A => i₁ x e) = {⟨v, hv⟩, ⟨w, hw⟩} := by
        ext x
        simp [hvw, Subtype.ext_iff]
      rw [h3, ← Finset.sum_filter, h4, Finset.sum_pair fun h => hne (congrArg Subtype.val h)]
    ext g
    rw [Submodule.mem_span_singleton]
    constructor
    · intro hg
      refine ⟨g ⟨a, ha⟩, funext fun x => ?_⟩
      obtain ⟨h, hx⟩ := hconn {x | ∃ h : x ∈ A, g ⟨x, h⟩ = g ⟨a, ha⟩} (by
        rintro e he v w hv hw ⟨hvA, hgv⟩
        have hwA := hB w e he hw
        refine ⟨hwA, ?_⟩
        obtain ⟨p, q, hpq, h⟩ := h₁ e he
        have h3 := (hval g ⟨e, he⟩ (hB p e he ((h p).2 (.inl rfl)))
          (hB q e he ((h q).2 (.inr rfl))) hpq h).symm.trans (congrFun hg _)
        have h4 := CharTwo.add_eq_zero.1 h3
        rcases (h v).1 hv with rfl | rfl <;> rcases (h w).1 hw with rfl | rfl
        · exact hgv
        · exact h4.symm.trans hgv
        · exact h4.trans hgv
        · exact hgv) a ha x x.2 ⟨ha, rfl⟩
      simpa using hx.symm
    · rintro ⟨c, rfl⟩
      refine funext fun e => ?_
      obtain ⟨p, q, hpq, h⟩ := h₁ e e.2
      rw [hval _ e (hB p e e.2 ((h p).2 (.inl rfl))) (hB q e e.2 ((h q).2 (.inr rfl))) hpq h]
      exact CharTwo.add_self_eq_zero _
  have h3 : finrank (k) (LinearMap.ker N.transpose.mulVecLin) = 1 := by
    rw [hker']
    exact finrank_span_singleton fun h => one_ne_zero (congrFun h ⟨a, ha⟩)
  have h4 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  have h5 := LinearMap.finrank_range_add_finrank_ker N.transpose.mulVecLin
  have h6 : finrank (k) (LinearMap.range N.transpose.mulVecLin) =
      finrank (k) (LinearMap.range N.mulVecLin) := N.rank_transpose
  rw [finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h4 h5
  omega

omit [Fintype E] in
/-- The value of a boundary in terms of the number of incident elements. -/
theorem boundary_indicator_eq_zero_iff [CharP k 2] (S : Set F) (e : E) :
    boundary k i₂ (S.indicator 1) e = 0 ↔ ¬ Odd {f | f ∈ S ∧ i₂ e f}.ncard := by
  classical
  have h1 : boundary k i₂ (S.indicator 1) e = ({f | f ∈ S ∧ i₂ e f}.ncard : k) := by
    rw [boundary_apply, ncard_eq_toFinset_card', Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_congr rfl fun f _ => show (if i₂ e f then S.indicator (1 : F → k) f else 0) =
        if f ∈ S ∧ i₂ e f then ((1 : ℕ) : k) else 0 from ?_, ← Finset.sum_filter]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f
      simp
    · by_cases h2 : i₂ e f <;> by_cases h3 : f ∈ S <;> simp [h2, h3]
  rw [h1, CharP.cast_eq_zero_iff k 2, Nat.not_odd_iff_even, even_iff_two_dvd]

/-- The statement for a field with two elements. -/
private theorem ncard_add_ncard_le_iff_aux [CharP k 2] (hk : ∀ x : k, x ≠ 0 → x = 1)
    (h₁ : ∀ e, ∃ v w, v ≠ w ∧ ∀ x, i₁ x e ↔ x = v ∨ x = w)
    (h₂ : ∀ v f, (∃ e, i₁ v e ∧ i₂ e f) →
      ∃ e e', e ≠ e' ∧ ∀ x, i₁ v x ∧ i₂ x f ↔ x = e ∨ x = e')
    (hodd : ∀ S : Set F, S.Nonempty → ∃ e, Odd {f | f ∈ S ∧ i₂ e f}.ncard)
    (hconn : ∀ S : Set V, (∀ e v w, i₁ v e → i₁ w e → v ∈ S → w ∈ S) → ∀ v w, v ∈ S → w ∈ S)
    (heuler : Nat.card V + Nat.card F = Nat.card E + 1)
    (hB : ∀ v, ∀ e ∈ B, i₁ v e → v ∈ A) (hC : ∀ e, ∀ f ∈ C, i₂ e f → e ∈ B) (hA : A.Nonempty)
    (hconn' : ∀ S : Set V, (∀ e ∈ B, ∀ v w, i₁ v e → i₁ w e → v ∈ S → w ∈ S) →
      ∀ v ∈ A, ∀ w ∈ A, v ∈ S → w ∈ S) :
    A.ncard + C.ncard ≤ B.ncard + 1 ∧ (A.ncard + C.ncard = B.ncard + 1 ↔
      ∀ S : Set F, S.Nonempty → Disjoint S C → ∃ e ∉ B, Odd {f | f ∈ S ∧ i₂ e f}.ncard) := by
  classical
  let d₂ : (F → k) →ₗ[k] (E → k) := boundary k i₂
  have hind (x : F → k) : x = {f | x f ≠ 0}.indicator 1 := by
    funext f
    by_cases h : x f = 0
    · rw [indicator_of_notMem (show f ∉ {f | x f ≠ 0} from fun h' => h' h), h]
    · rw [indicator_of_mem h]
      exact hk _ h
  have hinj : Function.Injective d₂ := by
    refine (injective_iff_map_eq_zero d₂).2 fun x hx => ?_
    by_contra hne
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hne
    obtain ⟨e, he⟩ := hodd {f | x f ≠ 0} ⟨f, hf⟩
    rw [hind x] at hx
    exact (boundary_indicator_eq_zero_iff _ e).1 (congrFun hx e) he
  -- the boundary of a boundary
  have hzero : LinearMap.range d₂ ≤ LinearMap.ker (boundary k i₁) := by
    rintro _ ⟨x, rfl⟩
    refine funext fun v => ?_
    have h3 : boundary k i₁ (d₂ x) v = ∑ f, x f * ∑ e, if i₁ v e ∧ i₂ e f then 1 else 0 := by
      rw [boundary_apply]
      simp only [d₂, boundary_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : i₁ v e <;> simp [h]
    rw [h3]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases h : ∃ e, i₁ v e ∧ i₂ e f
    · obtain ⟨e, e', hne, h4⟩ := h₂ v f h
      have h5 : (Finset.univ.filter fun e => i₁ v e ∧ i₂ e f) = {e, e'} := by
        ext x
        simp [h4]
      rw [← Finset.sum_filter, h5, Finset.sum_pair hne, CharTwo.add_self_eq_zero, mul_zero]
    · push Not at h
      rw [Finset.sum_eq_zero fun e _ => ite_eq_right fun h' => (h e h'.1 h'.2).elim, mul_zero]
  -- every cycle is a boundary
  have hexact : LinearMap.range d₂ = LinearMap.ker (boundary k i₁) := by
    refine Submodule.eq_of_le_of_finrank_eq hzero ?_
    have h3 := finrank_cycles (k := k) (i₁ := i₁) (A := univ) (B := univ) (fun e _ => h₁ e)
      (fun _ _ _ _ => mem_univ _) (hA.mono (subset_univ _))
      (fun S hS v _ w _ => hconn S (fun e => hS e (mem_univ e)) v w)
    have h4 : supported k (univ : Set E) = ⊤ := top_le_iff.1 fun x _ e he => (he (mem_univ e)).elim
    rw [h4, inf_top_eq, ncard_univ, ncard_univ] at h3
    rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, ← Nat.card_eq_fintype_card]
    omega
  have hle : supported k C ≤ (supported k B).comap d₂ := by
    intro x hx e he
    change boundary k i₂ x e = 0
    rw [boundary_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hf : i₂ e f
    · rw [ite_eq_left hf]
      exact hx f fun h => he (hC e f h hf)
    · exact ite_eq_right hf
  have hdim : finrank (k) ↥((supported k B).comap d₂) + A.ncard = B.ncard + 1 := by
    rw [← finrank_cycles (k := k) (fun e _ => h₁ e) hB hA hconn', ← hexact,
      ← Submodule.map_comap_eq]
    rw [(Submodule.equivMapOfInjective d₂ hinj _).finrank_eq]
  have hleC := Submodule.finrank_mono hle
  rw [finrank_supported] at hleC
  refine ⟨by omega, ?_⟩
  have key : A.ncard + C.ncard = B.ncard + 1 ↔ (supported k B).comap d₂ ≤ supported k C := by
    constructor
    · intro h
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_supported]; omega)).ge
    · intro h
      have := Submodule.finrank_mono h
      rw [finrank_supported] at this
      omega
  rw [key]
  constructor
  · rintro h S ⟨f, hf⟩ hSC
    by_contra hcon
    have h3 : S.indicator (1 : F → k) ∈ supported k C := h fun e he =>
      (boundary_indicator_eq_zero_iff S e).2 fun h' => hcon ⟨e, he, h'⟩
    have h4 := h3 f (disjoint_left.1 hSC hf)
    rw [indicator_of_mem hf] at h4
    exact one_ne_zero h4
  · intro h x hx f hf
    by_contra hne
    -- remove the part in the subcomplex
    let S : Set F := {f | x f ≠ 0 ∧ f ∉ C}
    obtain ⟨e, he, hodd'⟩ := h S ⟨f, hne, hf⟩ (disjoint_left.2 fun _ h => h.2)
    have h3 : x - S.indicator 1 ∈ supported k C := fun g hg => by
      by_cases hxg : x g = 0
      · simp [S, hxg]
      · have h4 : g ∈ S := ⟨hxg, hg⟩
        rw [Pi.sub_apply, indicator_of_mem h4]
        exact sub_eq_zero.2 (hk _ hxg)
    have h4 := sub_mem hx (hle h3)
    rw [sub_sub_cancel] at h4
    exact (boundary_indicator_eq_zero_iff S e).1 (h4 e he) hodd'

/-- **Subcomplexes of a disk and their complements.** -/
theorem ncard_add_ncard_le_iff (h₁ : ∀ e, ∃ v w, v ≠ w ∧ ∀ x, i₁ x e ↔ x = v ∨ x = w)
    (h₂ : ∀ v f, (∃ e, i₁ v e ∧ i₂ e f) →
      ∃ e e', e ≠ e' ∧ ∀ x, i₁ v x ∧ i₂ x f ↔ x = e ∨ x = e')
    (hodd : ∀ S : Set F, S.Nonempty → ∃ e, Odd {f | f ∈ S ∧ i₂ e f}.ncard)
    (hconn : ∀ S : Set V, (∀ e v w, i₁ v e → i₁ w e → v ∈ S → w ∈ S) → ∀ v w, v ∈ S → w ∈ S)
    (heuler : Nat.card V + Nat.card F = Nat.card E + 1)
    (hB : ∀ v, ∀ e ∈ B, i₁ v e → v ∈ A) (hC : ∀ e, ∀ f ∈ C, i₂ e f → e ∈ B) (hA : A.Nonempty)
    (hconn' : ∀ S : Set V, (∀ e ∈ B, ∀ v w, i₁ v e → i₁ w e → v ∈ S → w ∈ S) →
      ∀ v ∈ A, ∀ w ∈ A, v ∈ S → w ∈ S) :
    A.ncard + C.ncard ≤ B.ncard + 1 ∧ (A.ncard + C.ncard = B.ncard + 1 ↔
      ∀ S : Set F, S.Nonempty → Disjoint S C → ∃ e ∉ B, Odd {f | f ∈ S ∧ i₂ e f}.ncard) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ncard_add_ncard_le_iff_aux (k := ZMod 2) (fun x => by decide +revert) h₁ h₂ hodd hconn heuler hB
    hC hA hconn'

end TopComb.ParityChains
