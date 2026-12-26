module

public import TopComb.CoxeterCatalan.AbsolutePoset
public import TopComb.CoxeterCatalan.BraidReflections
public import TopComb.CoxeterCatalan.Hurwitz

/-!
# The dual presentation of the Artin groups of finite type

Let `cs` be a finite Coxeter system and let `c` be the product of all simple reflections in some
order. The dual braid group of `c` has a generator `[t]` for every reflection `t`, and the relation
`[t] [u] = [t u t] [t]` for all reflections `t, u` such that `t u` is below `c` in the absolute
order.

* `TopComb.CoxeterCatalan.DualBraidGroup cs c`, `TopComb.CoxeterCatalan.DualBraidGroup.gen`.
* `TopComb.CoxeterCatalan.exists_mulEquiv_dualBraidGroup`: **the dual braid group is the Artin
  group**; the isomorphism maps the generator `σ i` to `[s i]`. This is the dual presentation of D.
  Bessis; for the symmetric group and the long cycle it is the presentation of J. Birman, K. H. Ko
  and S. J. Lee.

The proof does not use the classification. The homomorphism from the Artin group exists since the
dual relations in a dihedral subgroup imply the braid relation, and it is surjective since the
Hurwitz moves act transitively on the reflection factorizations of `c`. The inverse homomorphism
maps `[t]` to the braid reflection of `t`.

## References

* D. Bessis, *The dual braid monoid*, Ann. Sci. École Norm. Sup. 36 (2003), 647–683.
* J. Birman, K. H. Ko, S. J. Lee, *A new approach to the word and conjugacy problems in the braid
  groups*, Adv. Math. 139 (1998), 322–353.
-/

@[expose] public section

open Module Submodule Set CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement ArtinGroups

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)

/-! ### The dual braid group -/

/-- The dual braid relations `[t] [u] = [t u t] [t]` for the reflections `t, u` such that `t u` is
below `c` in the absolute order. -/
def dualRelations (c : G) : Set (FreeGroup {t : G // cs.IsReflection t}) :=
  {r | ∃ t u v : {t : G // cs.IsReflection t}, v.1 = t.1 * u.1 * t.1 ∧
    AbsolutePoset.of cs (t.1 * u.1) ≤ AbsolutePoset.of cs c ∧
      r = FreeGroup.of t * FreeGroup.of u * (FreeGroup.of v * FreeGroup.of t)⁻¹}

/-- **The dual braid group** of a Coxeter element `c`: it has a generator for every reflection and
the dual braid relations. -/
abbrev DualBraidGroup (c : G) : Type _ := PresentedGroup (dualRelations cs c)

namespace DualBraidGroup

variable {cs} {c : G}

/-- The generators of the dual braid group. -/
def gen (c : G) (t : {t : G // cs.IsReflection t}) : DualBraidGroup cs c := PresentedGroup.of t

/-- The dual braid relations. -/
theorem gen_mul_gen {t u v : {t : G // cs.IsReflection t}} (hv : v.1 = t.1 * u.1 * t.1)
    (h : AbsolutePoset.of cs (t.1 * u.1) ≤ AbsolutePoset.of cs c) :
    gen c t * gen c u = gen c v * gen c t :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (rels := dualRelations cs c) ⟨t, u, v, hv, h, rfl⟩)

/-- The homomorphism that is given by the images of the generators. -/
def lift {H : Type*} [Group H] (f : {t : G // cs.IsReflection t} → H)
    (hf : ∀ t u v : {t : G // cs.IsReflection t}, v.1 = t.1 * u.1 * t.1 →
      AbsolutePoset.of cs (t.1 * u.1) ≤ AbsolutePoset.of cs c → f t * f u = f v * f t) :
    DualBraidGroup cs c →* H :=
  PresentedGroup.toGroup (f := f) <| by
    rintro _ ⟨t, u, v, hv, h, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 (hf t u v hv h)

theorem lift_gen {H : Type*} [Group H] (f : {t : G // cs.IsReflection t} → H) (hf) (t) :
    lift (c := c) f hf (gen c t) = f t := PresentedGroup.toGroup.of _

theorem closure_range_gen : Subgroup.closure (range (gen (cs := cs) c)) = ⊤ :=
  PresentedGroup.closure_range_of _

variable (cs) in
/-- The simple reflections. -/
def simpleReflection (i : B) : {t : G // cs.IsReflection t} :=
  ⟨cs.simple i, cs.isReflection_simple i⟩

/-- **The dual relations imply the braid relation.** If `s i * s j` is below `c`, then the
generators of `s i` and `s j` satisfy the braid relation. -/
theorem braid_relation {i j : B}
    (h : AbsolutePoset.of cs (cs.simple i * cs.simple j) ≤ AbsolutePoset.of cs c) :
    ((CoxeterSystem.braidWord M i j).map fun k => gen c (simpleReflection cs k)).prod =
      ((CoxeterSystem.braidWord M j i).map fun k => gen c (simpleReflection cs k)).prod := by
  set d := cs.simple i * cs.simple j with hd
  have hdi : d⁻¹ = cs.simple j * cs.simple i := by
    rw [hd, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  -- the reflections of the dihedral subgroup
  have ht : ∀ n : ℕ, cs.IsReflection (cs.simple i * d ^ n) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [pow_zero, mul_one]; exact cs.isReflection_simple i
    | one => rw [pow_one, hd, cs.simple_mul_simple_cancel_left]; exact cs.isReflection_simple j
    | more n h₁ _ =>
      have h₂ : cs.simple i * d ^ (n + 2) = d⁻¹ * (cs.simple i * d ^ n) * d⁻¹⁻¹ := by
        have h₃ : d⁻¹ * cs.simple i = cs.simple i * d := by
          rw [hdi, hd, cs.simple_mul_simple_cancel_left, cs.simple_mul_simple_cancel_right]
        rw [← mul_assoc, h₃, inv_inv, pow_succ, pow_succ']
        simp only [mul_assoc]
      rw [h₂]
      exact h₁.conj _
  let t (n : ℕ) : {t : G // cs.IsReflection t} := ⟨cs.simple i * d ^ n, ht n⟩
  have hdd : ∀ n : ℕ, cs.simple i * d ^ n * cs.simple i = (d ^ n)⁻¹ := by
    intro n
    have h₁ : cs.simple i * d * (cs.simple i)⁻¹ = d⁻¹ := by
      rw [hdi, hd, cs.inv_simple, cs.simple_mul_simple_cancel_left]
    have h₂ := conj_pow (a := cs.simple i) (b := d) (i := n)
    rw [h₁, cs.inv_simple, inv_pow] at h₂
    exact h₂.symm
  have htt : ∀ n, (t n).1 * (t (n + 1)).1 = d := fun n => by
    change cs.simple i * d ^ n * (cs.simple i * d ^ (n + 1)) = d
    rw [← mul_assoc, hdd, pow_succ, inv_mul_cancel_left]
  have h₀ : t 0 = simpleReflection cs i := Subtype.ext (by
    change cs.simple i * d ^ 0 = cs.simple i
    rw [pow_zero, mul_one])
  have h₁ : t 1 = simpleReflection cs j := Subtype.ext (by
    change cs.simple i * d ^ 1 = cs.simple j
    rw [pow_one, hd, cs.simple_mul_simple_cancel_left])
  -- the products of neighbors
  have hδ : ∀ n, gen c (t n) * gen c (t (n + 1)) = gen c (t 0) * gen c (t 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      refine gen_mul_gen ?_ (by rw [htt]; exact h)
      rw [htt, ← htt n, mul_assoc]
      have : (t (n + 1)).1 * (t (n + 1)).1 = 1 := (ht (n + 1)).mul_self
      rw [this, mul_one]
  -- the alternating products
  let g (k : B) := gen c (simpleReflection cs k)
  have hp : ∀ n, ((alternatingWord i j (n + 1)).map g).prod =
      ((alternatingWord i j n).map g).prod * gen c (t (n + 1)) := by
    intro n
    induction n with
    | zero => simp [alternatingWord, g, h₁]
    | succ n ih =>
      have h₂ : ((alternatingWord i j (n + 2)).map g).prod =
          ((alternatingWord i j n).map g).prod * (gen c (t 0) * gen c (t 1)) := by
        rw [alternatingWord_succ, alternatingWord_succ, h₀, h₁]
        simp [g]
      rw [h₂, ← hδ (n + 1), ← mul_assoc, ← ih]
  change ((alternatingWord i j (M i j)).map g).prod = ((alternatingWord j i (M j i)).map g).prod
  rw [M.symmetric j i]
  rcases hm : M i j with _ | n
  · rfl
  · have h₂ : t (n + 1) = t 0 := Subtype.ext (by
      change cs.simple i * d ^ (n + 1) = cs.simple i * d ^ 0
      rw [← hm, hd, cs.simple_mul_simple_pow, pow_zero])
    rw [hp, h₂, h₀, alternatingWord_succ]
    simp [g]

end DualBraidGroup

/-! ### The braid reflections satisfy the dual relations -/

section Lifts

variable {cs} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e) [Finite G] [FiniteDimensional ℝ V] {ω κ : List B} {i : B}
  {t u v : G} {a b a' : ArtinGroup M}
include h

/-- The conjugation by the first letter for all reflections, if the word contains all letters. -/
theorem IsLift.rotate_of_forall_mem (hκ : (i :: κ).Nodup) (hκ' : ∀ j, j ∈ i :: κ)
    (ha : IsLift cs ρ e (i :: κ) t a) : IsLift cs ρ e (κ ++ [i]) (cs.simple i * t * cs.simple i)
      ((ArtinGroup.gen M i)⁻¹ * a * ArtinGroup.gen M i) := by
  by_cases ht : t = cs.simple i
  · subst ht
    have hp := List.perm_append_singleton i κ
    obtain ⟨b, hb⟩ := h.exists_isLift (hp.nodup_iff.2 hκ) (fun j => hp.mem_iff.2 (hκ' j))
      (cs.isReflection_simple i)
    have h₁ := hb.eq_gen h
    rw [ha.eq_gen h, cs.simple_mul_simple_self, one_mul, inv_mul_cancel, one_mul]
    exact h₁ ▸ hb
  · exact ha.rotate h hκ ht

/-- **The braid reflections satisfy the dual relations.** -/
theorem IsLift.mul_eq (hω : ω.Nodup) (hω' : ∀ j, j ∈ ω) (hle : AbsLE (ρ (t * u)) (coxElt (ω.map e)))
    (hv : v = t * u * t) (ha : IsLift cs ρ e ω t a) (hb : IsLift cs ρ e ω u b)
    (ha' : IsLift cs ρ e ω v a') : a * b = a' * a := by
  have : Finite ρ.range := Set.finite_range ρ
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList_of_nodup hx hω
  obtain ⟨β, hβ, hβP, ht⟩ := ha.exists_root h
  refine hs.rotation_induction (P := fun l w => ∀ (ω : List B), ω.Nodup → (∀ j, j ∈ ω) →
    ω.map e = l → ∀ (t u v : G) (a b a' : ArtinGroup M), w ∈ roots ρ.range → ρ t = vrefl w →
      AbsLE (ρ (t * u)) (coxElt (ω.map e)) → v = t * u * t → IsLift cs ρ e ω t a →
        IsLift cs ρ e ω u b → IsLift cs ρ e ω v a' → a * b = a' * a) ?_ ?_ hβP
    (ne_zero_of_mem_roots hβ) ω hω hω' rfl t u v a b a' hβ ht hle hv ha hb ha'
  · rintro α l w hs hw - h₁ (_ | ⟨i, κ⟩) hκ hκ' he t u v a b a' hwr ht hle hv ha hb ha'
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hwi : w = e i := by
      by_contra hne
      exact (hs.coxForm_head_nonpos hxr hwr hw hne).not_gt h₁
    obtain rfl : t = cs.simple i := h.injective (by rw [ht, hwi, h.map_simple])
    obtain ⟨γ, hγ, hγP, hu⟩ := hb.exists_root h
    have hγP' := posCone_map_le _ hγP
    have hag := ha.eq_gen h
    by_cases hγi : γ = e i
    · obtain rfl : u = cs.simple i := h.injective (by rw [hu, hγi, h.map_simple])
      rw [cs.simple_mul_simple_self, one_mul] at hv
      subst hv
      rw [hag, hb.eq_gen h, ha'.eq_gen h]
    · -- the root of `u` is in the span of the other simple roots
      have hneg : γ ∉ ℝ ∙ e i := fun h₂ => by
        obtain ⟨c, hc⟩ := mem_span_singleton.1 h₂
        rcases eq_or_eq_neg_of_smul hγ.1 (h.mem_roots_basis i).1 hc.symm with h₃ | h₃
        · exact hγi h₃
        · exact ne_zero_of_mem_roots (h.mem_roots_basis i) (h.eq_zero_of_neg_mem
            (subset_span (mem_range_self i)) (h₃ ▸ hγP'))
      rw [map_mul, h.map_simple, hu] at hle
      have h₂ : coxForm (coxElt ((i :: κ).map e)) γ (e i) = 0 :=
        (absLE_vrefl_mul_vrefl_iff (h.linearIndependent.ne_zero i) (ne_zero_of_mem_roots hγ)
          (hs.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self))
          (hs.mem_movedSpace_of_mem_posCone hγP) hneg).1 hle
      rw [← (h.mem_span_compl_iff hκ hκ' hγP').1, ← setOf_mem_map_eq hκ hκ'] at h₂
      have hκn := (List.nodup_cons.1 hκ).2
      have hγκ := h.mem_posCone_of_mem_span hκn hγ hγP' h₂
      have hb₁ := hb.of_sublist h hκ (List.sublist_cons_self i κ) hγ hγκ hu
      have ha₁ := ha'.rotate_of_forall_mem h hκ hκ'
      have hvu : cs.simple i * v * cs.simple i = u := by
        rw [hv]
        simp [mul_assoc]
      rw [hvu] at ha₁
      have ha₂ := ha₁.of_sublist h ((List.perm_append_singleton i κ).nodup_iff.2 hκ)
        (List.sublist_append_left κ [i]) hγ hγκ hu
      rw [hb₁.unique h hκn ha₂, hag]
      group
  · rintro α l w hs hw - h₁ hw' ih (_ | ⟨i, κ⟩) hκ hκ' he t u v a b a' hwr ht hle hv ha hb ha'
    · cases he
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 he
    have hp := List.perm_append_singleton i κ
    have h₃ := ih (κ ++ [i]) (hp.nodup_iff.2 hκ) (fun j => hp.mem_iff.2 (hκ' j)) (by simp)
      (cs.simple i * t * cs.simple i) (cs.simple i * u * cs.simple i)
      (cs.simple i * v * cs.simple i) _ _ _
      (apply_mem_roots (h.mem_roots_basis i).2 hwr) (by
        rw [map_mul, map_mul, ht, h.map_simple, vrefl_map, vrefl_inv])
      (by
        have h₄ : cs.simple i * t * cs.simple i * (cs.simple i * u * cs.simple i) =
            cs.simple i * (t * u) * cs.simple i := by simp [mul_assoc]
        have h₅ : coxElt ((κ ++ [i]).map e) =
            vrefl (e i) * coxElt ((i :: κ).map e) * (vrefl (e i))⁻¹ := by
          rw [List.map_append, List.map_cons, List.map_nil, coxElt_append_singleton, List.map_cons]
        rw [h₄, h₅, map_mul, map_mul, h.map_simple]
        nth_rw 2 [← vrefl_inv (e i)]
        exact (AbsLE.conj_iff _).2 hle)
      (by rw [hv]; simp [mul_assoc])
      (ha.rotate_of_forall_mem h hκ hκ') (hb.rotate_of_forall_mem h hκ hκ')
      (ha'.rotate_of_forall_mem h hκ hκ')
    have h₄ := congrArg (fun y => ArtinGroup.gen M i * y * (ArtinGroup.gen M i)⁻¹) h₃
    simpa [mul_assoc] using h₄

end IsOrthogonalRep

end Lifts

/-! ### The dual presentation -/

section Main

variable {cs} [Finite G] {ω : List B} (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)

omit [Finite G] [Group G] in
theorem pair_sublist_or {i j : B} (hi : i ∈ ω) (hj : j ∈ ω) (hij : i ≠ j) :
    [i, j].Sublist ω ∨ [j, i].Sublist ω := by
  induction ω with
  | nil => simp at hi
  | cons k ω ih =>
    rcases List.mem_cons.1 hi with rfl | hi'
    · exact Or.inl (List.Sublist.cons_cons _
        (List.singleton_sublist.2 ((List.mem_cons.1 hj).resolve_left hij.symm)))
    · rcases List.mem_cons.1 hj with rfl | hj'
      · exact Or.inr ((List.singleton_sublist.2 hi').cons_cons _)
      · exact (ih hi' hj').imp (fun h => h.cons _) fun h => h.cons _

/-- The product of two different simple reflections in one of the two orders is below the Coxeter
element. -/
theorem simple_mul_simple_le (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) {i j : B} (hij : [i, j].Sublist ω) :
    AbsolutePoset.of cs (cs.simple i * cs.simple j) ≤ AbsolutePoset.of cs (cs.wordProd ω) := by
  classical
  let _ : Fintype B := ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList_of_nodup hx hω
  have h₁ := hs.absLE_of_sublist (hij.map e)
  rw [← h.map_wordProd, ← h.map_wordProd, cs.wordProd_cons, cs.wordProd_singleton] at h₁
  exact (AbsolutePoset.le_iff_absLE h).2 h₁

open DualBraidGroup

/-- The dual braid group is generated by the simple reflections. -/
theorem closure_range_gen_simpleReflection (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    Subgroup.closure (range fun i => gen (cs.wordProd ω) (simpleReflection cs i)) = ⊤ := by
  classical
  let _ : Fintype B := ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  have : Finite ρ.range := Set.finite_range ρ
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨-, hs⟩ := h.isSimpleList_of_nodup hx hω
  set c := cs.wordProd ω with hc
  have hrank : movedRank (ρ c) = ω.length := by
    rw [hc, h.map_wordProd, hs.movedRank_coxElt, List.length_map]
  set H := Subgroup.closure (range fun i => gen c (simpleReflection cs i)) with hH
  -- the rank of a product of reflections
  have hr : ∀ m : List G, (∀ t ∈ m, cs.IsReflection t) → movedRank (ρ m.prod) ≤ m.length := by
    intro m hm
    obtain ⟨l, hl, -, hlm⟩ := h.exists_map_vrefl_eq hm
    rw [map_list_prod, hlm, ← hl]
    exact movedRank_prod_vrefl_le l
  -- shortest factorizations with all generators in the subgroup
  let Q (m : List G) : Prop := (∀ t ∈ m, cs.IsReflection t) ∧ m.prod = c ∧ m.length = ω.length
  let R (m : List G) : Prop := ∀ t ∈ m, ∀ ht : cs.IsReflection t, gen c ⟨t, ht⟩ ∈ H
  have hmove : ∀ m m', HurwitzMove m m' → (Q m ↔ Q m') ∧ (Q m → (R m ↔ R m')) := by
    rintro _ _ ⟨l₁, l₂, t, u⟩
    have hQ : Q (l₁ ++ t :: u :: l₂) ↔ Q (l₁ ++ (t * u * t⁻¹) :: t :: l₂) := by
      have h₁ := (HurwitzMove.move l₁ l₂ t u).prod_eq
      simp only [Q, ← h₁, List.length_append, List.length_cons]
      refine and_congr_left' ?_
      simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq,
        cs.isReflection_conj_iff]
      tauto
    refine ⟨hQ, fun hm => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hm
    have ht : cs.IsReflection t := h₁ t (by simp)
    have hu : cs.IsReflection u := h₁ u (by simp)
    have htu : cs.IsReflection (t * u * t⁻¹) := hu.conj t
    -- the dual relation
    have hle : AbsolutePoset.of cs (t * u) ≤ AbsolutePoset.of cs c := by
      rw [AbsolutePoset.le_iff_absLE h]
      change movedRank (ρ (t * u)) + movedRank ((ρ (t * u))⁻¹ * ρ c) = movedRank (ρ c)
      have h₄ := hr [t, u] (by simp [ht, hu])
      have h₅ := hr (l₁.map (MulAut.conj (t * u)⁻¹) ++ l₂) (by
        intro r hr'
        rcases List.mem_append.1 hr' with hr' | hr'
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
          exact (h₁ q (by simp [hq])).conj _
        · exact h₁ r (by simp [hr']))
      have h₆ : (l₁.map (MulAut.conj (t * u)⁻¹) ++ l₂).prod = (t * u)⁻¹ * c := by
        rw [← h₂, List.prod_append, ← map_list_prod, MulAut.conj_apply]
        simp only [List.prod_append, List.prod_cons]
        group
      rw [h₆, map_mul, map_inv, List.length_append, List.length_map] at h₅
      have h₇ := movedRank_mul_le (ρ (t * u)) ((ρ (t * u))⁻¹ * ρ c)
      rw [mul_inv_cancel_left] at h₇
      simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil] at h₄
      simp only [List.length_append, List.length_cons] at h₃
      omega
    have hrel := gen_mul_gen (c := c) (t := ⟨t, ht⟩) (u := ⟨u, hu⟩) (v := ⟨t * u * t⁻¹, htu⟩)
      (by change t * u * t⁻¹ = t * u * t; rw [ht.inv]) hle
    have hiff : gen c ⟨t, ht⟩ ∈ H → (gen c ⟨u, hu⟩ ∈ H ↔ gen c ⟨t * u * t⁻¹, htu⟩ ∈ H) := by
      intro h₄
      rw [← H.mul_mem_cancel_left h₄ (y := gen c ⟨u, hu⟩), hrel, H.mul_mem_cancel_right h₄]
    simp only [R, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq]
    constructor
    · rintro ⟨h₄, h₅, h₆, h₇⟩
      exact ⟨h₄, fun _ => (hiff (h₅ ht)).1 (h₆ hu), h₅, h₇⟩
    · rintro ⟨h₄, h₅, h₆, h₇⟩
      exact ⟨h₄, h₆, fun _ => (hiff (h₆ ht)).2 (h₅ htu), h₇⟩
  have hequiv : ∀ m m', HurwitzEquiv m m' → (Q m ↔ Q m') ∧ (Q m → (R m ↔ R m')) := by
    intro m m' hm
    induction hm with
    | rel m m' hm => exact hmove m m' hm
    | refl m => exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    | symm m m' _ ih => exact ⟨ih.1.symm, fun hm => (ih.2 (ih.1.2 hm)).symm⟩
    | trans m m' m'' _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun hm => (ih₁.2 hm).trans (ih₂.2 (ih₁.1.1 hm))⟩
  rw [eq_top_iff, ← closure_range_gen, Subgroup.closure_le]
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  -- a shortest factorization that begins with `t`
  obtain ⟨m, hm, hm', hml⟩ : ∃ m : List G, (∀ u ∈ m, cs.IsReflection u) ∧ m.prod = t * c ∧
      m.length = movedRank (ρ (t * c)) := by
    obtain ⟨l, hl, hl', hll⟩ := h.isReflectionGroup.exists_list (g := ρ (t * c)) ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : l.map vrefl ∈ range (List.map ρ) := by
      rw [range_list_map]
      intro a ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
      exact (hl v hv).2
    refine ⟨m, fun u hu => ?_, h.injective ?_, ?_⟩
    · have h₁ : ρ u ∈ l.map vrefl := hm ▸ List.mem_map_of_mem hu
      obtain ⟨v, hv, hvu⟩ := List.mem_map.1 h₁
      exact h.isReflection_iff.2 ⟨v, hl v hv, hvu⟩
    · rw [map_list_prod, hm, hl']
    · rw [← hll, ← List.length_map (as := m) ρ, hm, List.length_map]
  have hrt : movedRank (ρ (t * c)) + 1 = movedRank (ρ c) := by
    obtain ⟨v, hv, hvt⟩ := h.isReflection_iff.1 ht
    rw [map_mul, ← hvt]
    refine movedRank_vrefl_mul (ne_zero_of_mem_roots hv) ?_
    rw [(h.isCoxeterElement_wordProd hω hω').movedSpace_eq]
    exact subset_span hv
  have hQ : Q (t :: m) := by
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ht
      · exact hm u hu
    · rw [List.prod_cons, hm', ← mul_assoc, ht.mul_self, one_mul]
    · rw [List.length_cons, hml, hrt, hrank]
  have h₁ := hurwitzEquiv_map_simple cs hω hω' hQ.1 hQ.2.1 hQ.2.2
  refine ((hequiv _ _ h₁).2 hQ).2 (fun u hu hu' => ?_) t List.mem_cons_self ht
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
  exact Subgroup.subset_closure ⟨i, rfl⟩

/-- **The dual presentation of the Artin groups of finite type.** Let `c` be the product of all
simple reflections of a finite Coxeter group in some order. The Artin group is isomorphic to the
group with a generator `[t]` for every reflection `t` and the relations `[t] [u] = [t u t] [t]` for
`t u ≤ c`; the generator `σ i` corresponds to `[s i]`. (D. Bessis, *The dual braid monoid*, 2003.)
-/
theorem exists_mulEquiv_dualBraidGroup (cs : CoxeterSystem M G) (hω : ω.Nodup)
    (hω' : ∀ i, i ∈ ω) : ∃ φ : ArtinGroup M ≃* DualBraidGroup cs (cs.wordProd ω),
      ∀ i, φ (ArtinGroup.gen M i) = gen _ (simpleReflection cs i) := by
  classical
  let _ : Fintype B := ⟨ω.toFinset, fun i => List.mem_toFinset.2 (hω' i)⟩
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  -- the homomorphism to the dual braid group
  let φ : ArtinGroup M →* DualBraidGroup cs (cs.wordProd ω) :=
    ArtinGroup.lift M (fun i => gen _ (simpleReflection cs i)) fun i j => by
      by_cases hij : i = j
      · rw [hij]
      · rcases pair_sublist_or (hω' i) (hω' j) hij with h₁ | h₁
        · exact braid_relation (simple_mul_simple_le hω hω' h₁)
        · exact (braid_relation (simple_mul_simple_le hω hω' h₁)).symm
  have hφ : ∀ i, φ (ArtinGroup.gen M i) = gen _ (simpleReflection cs i) := fun i =>
    ArtinGroup.lift_gen ..
  -- the homomorphism to the Artin group
  choose f hf using fun t : {t : G // cs.IsReflection t} => h.exists_isLift hω hω' t.2
  let ψ : DualBraidGroup cs (cs.wordProd ω) →* ArtinGroup M := lift f fun t u v hv hle =>
    (hf t).mul_eq h hω hω' (by
      rw [AbsolutePoset.le_iff_absLE h] at hle
      rw [← h.map_wordProd]
      exact hle) hv (hf u) (hf v)
  have hψφ : ψ.comp φ = MonoidHom.id _ := ArtinGroup.hom_ext M fun i => by
    rw [MonoidHom.comp_apply, hφ, lift_gen]
    exact (hf (simpleReflection cs i)).eq_gen h
  have hinj : Function.Injective φ := Function.LeftInverse.injective (g := ψ) fun a =>
    DFunLike.congr_fun hψφ a
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_range_gen_simpleReflection hω hω',
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hφ i⟩
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, hφ⟩

end Main

end TopComb.CoxeterCatalan
