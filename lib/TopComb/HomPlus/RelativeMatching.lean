module

public import TopComb.HomPlus.SecondPage
public import TopComb.SpectralSequence.ReducedCells

/-!
# Subcomplexes with the same cohomology

Let `L' ≤ L` be complexes of joins of simplices. Suppose that the cells of `L` that do not belong to
`L'` are the pairs `{a, a ∪ {(v, w)}}` of a matching, where the vertex `(v, w)` depends on the lower
cell `a`, and that the matching is acyclic: there is a rank function such that the other lower cells
among the facets of the upper cell have a smaller rank. Then the restriction of cochains from `L` to
`L'` induces isomorphisms on cohomology, with arbitrary coefficients.

* `JoinComplex.RelMatching L L'`: such a matching.
* `JoinComplex.RelMatching.subsingleton_homology`: the cohomology of the relative cochains vanishes.
* `JoinComplex.RelMatching.bijective_restrictMap`: the restriction is an isomorphism on cohomology.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.13, p. 189, for the
  geometric version.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb.JoinComplex

universe u

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W]

/-- A matching of the cells of `L` that do not belong to `L'`: every lower cell `a` is matched with
the cell that has one more vertex `(vertex a, elt a)`, and there is a rank function that decreases
from `a` to the other lower cells among the facets of its partner. -/
structure RelMatching (L L' : JoinComplex V W) where
  /-- The lower cells. -/
  Low : (V → Finset W) → Prop
  /-- The factor in which the partner of `a` is larger. -/
  vertex : (V → Finset W) → V
  /-- The element that is added in this factor. -/
  elt : (V → Finset W) → W
  /-- The rank function. -/
  rk : (V → Finset W) → ℕ
  /-- The lower cells do not belong to `L'`. -/
  notMem : ∀ a, Low a → a ∉ L'
  /-- The added element is new. -/
  elt_notMem : ∀ a, Low a → elt a ∉ a (vertex a)
  /-- The partners are cells of `L`. -/
  up_mem : ∀ a, Low a → Function.update a (vertex a) (insert (elt a) (a (vertex a))) ∈ L
  /-- Every other cell is the partner of a lower cell. -/
  exists_low : ∀ η ∈ L, η ∉ L' → ¬ Low η →
    ∃ a, Low a ∧ Function.update a (vertex a) (insert (elt a) (a (vertex a))) = η
  /-- The rank decreases. -/
  rk_lt : ∀ a, Low a → ∀ v, ∀ w ∈ Function.update a (vertex a) (insert (elt a) (a (vertex a))) v,
    (v, w) ≠ (vertex a, elt a) →
      Low (eraseAt (Function.update a (vertex a) (insert (elt a) (a (vertex a)))) v w) →
        rk (eraseAt (Function.update a (vertex a) (insert (elt a) (a (vertex a)))) v w) < rk a

namespace RelMatching

variable {L L' : JoinComplex V W} (A : RelMatching L L')

/-- The partner of a lower cell. -/
def up (a : V → Finset W) : V → Finset W :=
  Function.update a (A.vertex a) (insert (A.elt a) (a (A.vertex a)))

variable {A} {a : V → Finset W}

omit [Fintype V] in
theorem elt_mem_up (a : V → Finset W) : A.elt a ∈ A.up a (A.vertex a) := by
  rw [up, Function.update_self]
  exact mem_insert_self _ _

omit [Fintype V] in
theorem eraseAt_up (ha : A.Low a) : eraseAt (A.up a) (A.vertex a) (A.elt a) = a := by
  rw [eraseAt, up, Function.update_self, Function.update_idem,
    erase_insert (A.elt_notMem a ha), Function.update_eq_self]

omit [Fintype V] in
theorem mem_of_low (ha : A.Low a) : a ∈ L := by
  have := L.lower (eraseAt_le (A.up a) (A.vertex a) (A.elt a)) (A.up_mem a ha)
  rwa [eraseAt_up ha] at this

omit [Fintype V] in
theorem up_notMem (ha : A.Low a) : A.up a ∉ L' := fun h => A.notMem a ha (by
  have := L'.lower (eraseAt_le (A.up a) (A.vertex a) (A.elt a)) h
  rwa [eraseAt_up ha] at this)

section Coboundary

variable {M : Type*} [AddCommGroup M]

variable (L L' M) in
open scoped Classical in
/-- The coboundary on the functions on the cells of `L` that do not belong to `L'`. -/
def relCob : ((V → Finset W) → M) →+ ((V → Finset W) → M) where
  toFun f η := if η ∈ L ∧ η ∉ L' then totalCob V W M f η else 0
  map_zero' := by
    funext η
    rw [map_zero, Pi.zero_apply, ite_self]
  map_add' f g := by
    funext η
    rw [map_add, Pi.add_apply, Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

theorem relCob_of_mem {η : V → Finset W} (h : η ∈ L) (h' : η ∉ L') (f : (V → Finset W) → M) :
    relCob L L' M f η = totalCob V W M f η := ite_eq_left ⟨h, h'⟩

theorem relCob_of_not {η : V → Finset W} (h : ¬ (η ∈ L ∧ η ∉ L')) (f : (V → Finset W) → M) :
    relCob L L' M f η = 0 := ite_eq_right h

/-- For functions that vanish on `L'`, the square of the coboundary is zero. -/
theorem relCob_relCob {f : (V → Finset W) → M} (hf : ∀ η ∈ L', f η = 0) :
    relCob L L' M (relCob L L' M f) = 0 := by
  funext η
  by_cases h : η ∈ L ∧ η ∉ L'
  · rw [relCob_of_mem h.1 h.2, Pi.zero_apply, ← Pi.zero_apply (M := fun _ => M) η,
      ← totalCob_totalCob f, totalCob_apply, totalCob_apply]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => congrArg _ ?_
    by_cases h' : eraseAt η v w ∈ L'
    · rw [relCob_of_not fun h'' => h''.2 h', totalCob_apply]
      refine (sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_).symm
      rw [hf _ (L'.lower (eraseAt_le _ _ _) h'), smul_zero]
    · exact relCob_of_mem (L.lower (eraseAt_le η v w) h.1) h' f
  · exact relCob_of_not h _

variable (A) in
theorem relCob_up (ha : A.Low a) (c : (V → Finset W) → M)
    (hc : ∀ b, (¬ A.Low b ∨ A.rk b < A.rk a) → c b = 0) :
    relCob L L' M c (A.up a) = joinSign (A.up a) (A.vertex a) (A.elt a) • c a := by
  have h0 : ∀ v, ∀ w ∈ A.up a v, (v, w) ≠ (A.vertex a, A.elt a) → c (eraseAt (A.up a) v w) = 0 := by
    intro v w hw hne
    refine hc _ ?_
    by_cases h : A.Low (eraseAt (A.up a) v w)
    · exact Or.inr (A.rk_lt a ha v w hw hne h)
    · exact Or.inl h
  have h₁ : A.up a ∈ L := A.up_mem a ha
  rw [relCob_of_mem h₁ (up_notMem ha), totalCob_apply,
    sum_eq_single_of_mem (A.vertex a) (mem_univ _) fun v _ hv => ?_,
    sum_eq_single_of_mem (A.elt a) (elt_mem_up a) fun w hw hne => ?_, eraseAt_up ha]
  · rw [h0 _ w hw fun h => hne (Prod.ext_iff.1 h).2, smul_zero]
  · exact sum_eq_zero fun w hw => by rw [h0 v w hw fun h => hv (Prod.ext_iff.1 h).1, smul_zero]

variable (A) in
/-- Every relative cocycle is the coboundary of a function on the lower cells. -/
theorem exists_eq_relCob {z : (V → Finset W) → M} (hz : ∀ η, ¬ (η ∈ L ∧ η ∉ L') → z η = 0)
    (hd : relCob L L' M z = 0) :
    ∃ g : (V → Finset W) → M, (∀ η, ¬ A.Low η → g η = 0) ∧ z = relCob L L' M g := by
  have hs : ∀ a, joinSign (A.up a) (A.vertex a) (A.elt a) *
      joinSign (A.up a) (A.vertex a) (A.elt a) = 1 := fun a => by
    rw [joinSign, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  obtain ⟨g, hg, h⟩ := exists_sub_eq_zero_of_matching (relCob L L' M) A.Low A.up A.rk _ hs
    (fun a ha c hc => A.relCob_up ha c hc) z
  have hg' : ∀ η ∈ L', g η = 0 := fun η hη => hg η fun h' => A.notMem η h' hη
  refine ⟨g, hg, sub_eq_zero.1 (eq_zero_of_matching (relCob L L' M) A.Low A.up A.rk _ hs
    (fun a ha c hc => A.relCob_up ha c hc) (fun η hη => ?_) fun a ha => ?_)⟩
  · by_cases h' : η ∈ L ∧ η ∉ L'
    · obtain ⟨a, ha, rfl⟩ := A.exists_low η h'.1 h'.2 hη
      exact h a ha
    · rw [Pi.sub_apply, hz η h', relCob_of_not h', sub_zero]
  · rw [map_sub, hd, relCob_relCob hg', sub_zero, Pi.zero_apply]

end Coboundary

variable {R : Type u} [CommRing R]

include A in
/-- The cohomology of the relative cochains vanishes. -/
theorem subsingleton_homology (h0 : (fun _ => ∅) ∈ L') (M : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton ((relCochainComplex R L M L').homology n) := by
  -- the relation between the coboundaries
  have hcob : ∀ {k : ℕ} (x : relCochains R L M L' k) (η : V → Finset W), size η = k + 2 →
      relCob L L' M (valueAt x.1) η = valueAt (coboundary R L M k x.1) η := by
    intro k x η hη
    by_cases h : η ∈ L ∧ η ∉ L'
    · rw [relCob_of_mem h.1 h.2, valueAt_of_mem _ h.1 hη]
      rfl
    · rw [relCob_of_not h]
      by_cases h' : η ∈ L
      · exact (valueAt_of_mem_relCochains (coboundary_mem_relCochains x.2)
          (not_not.1 fun h'' => h ⟨h', h''⟩)).symm
      · exact (valueAt_of_not _ fun h'' => h' h''.1).symm
  have hex : ∀ z : relCochains R L M L' n, coboundary R L M n z.1 = 0 →
      ∃ g : (V → Finset W) → M, (∀ η, ¬ A.Low η → g η = 0) ∧
        valueAt z.1 = relCob L L' M g := by
    intro z hz
    refine A.exists_eq_relCob (fun η hη => ?_) (funext fun η => ?_)
    · by_cases h : η ∈ L
      · exact valueAt_of_mem_relCochains z.2 (not_not.1 fun h' => hη ⟨h, h'⟩)
      · exact valueAt_of_not _ fun h' => h h'.1
    · by_cases hs : size η = n + 2
      · rw [hcob z η hs, hz]
        by_cases h : η ∈ L ∧ size η = n + 1 + 1
        · exact valueAt_of_mem _ h.1 h.2
        · exact valueAt_of_not _ h
      · by_cases h : η ∈ L ∧ η ∉ L'
        · rw [relCob_of_mem h.1 h.2, totalCob_apply]
          refine sum_eq_zero fun v _ => sum_eq_zero fun w hw => ?_
          rw [valueAt_of_not _ fun h' => hs ?_, smul_zero]
          have := size_eraseAt hw
          omega
        · exact relCob_of_not h _
  refine subsingleton_homology_of_exact _ (i := (ComplexShape.up ℕ).prev n) rfl
    (CochainComplex.next ℕ n) fun z hz => ?_
  change relCochains R L M L' n at z
  have hz' : coboundary R L M n z.1 = 0 := by
    rw [← relCochainComplex_d_apply z]
    exact congrArg Subtype.val hz
  obtain ⟨g, hg, h⟩ := hex z hz'
  have hg' : ∀ η ∈ L', g η = 0 := fun η hη => hg η fun h' => A.notMem η h' hη
  rcases n with _ | n
  · refine ⟨0, (map_zero _).trans (Subtype.ext (funext fun η => ?_)).symm⟩
    rw [← valueAt_coe z.1 η, h]
    by_cases h' : η.1 ∈ L ∧ η.1 ∉ L'
    · rw [relCob_of_mem h'.1 h'.2, totalCob_apply]
      refine sum_eq_zero fun v _ => sum_eq_zero fun w hw => ?_
      have h₁ : eraseAt η.1 v w = fun _ => ∅ := by
        rw [← size_eq_zero_iff]
        have := size_eraseAt hw
        have := η.2.2
        omega
      rw [h₁, hg' _ h0, smul_zero]
    · exact relCob_of_not h' _
  · rw [CochainComplex.prev_nat_succ]
    let y : relCochains R L M L' n := ⟨fun η => g η.1, fun η hη => hg' _ hη⟩
    refine ⟨y, Subtype.ext ((relCochainComplex_d_apply y).trans (funext fun η => ?_))⟩
    rw [← valueAt_coe z.1 η, h, ← valueAt_coe (coboundary R L M n y.1) η,
      ← hcob y η.1 η.2.2]
    by_cases h' : η.1 ∈ L ∧ η.1 ∉ L'
    · rw [relCob_of_mem h'.1 h'.2, relCob_of_mem h'.1 h'.2, totalCob_apply, totalCob_apply]
      refine sum_congr rfl fun v _ => sum_congr rfl fun w hw => congrArg _ ?_
      refine valueAt_of_mem _ (L.lower (eraseAt_le _ _ _) h'.1) ?_
      have := size_eraseAt hw
      have := η.2.2
      omega
    · rw [relCob_of_not h', relCob_of_not h']

include A in
/-- **The restriction of cochains to `L'` is an isomorphism on cohomology** in all degrees and for
all coefficients. -/
theorem bijective_restrictMap (h : L' ≤ L) (h0 : (fun _ => ∅) ∈ L') (M : ModuleCat.{u} R) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (restrictMap R M h) n) := by
  have h₁ := A.subsingleton_homology h0 M n
  have h₂ := A.subsingleton_homology h0 M (n + 1)
  constructor
  · refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap
      (restrictMap R M h) n).hom).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((shortExact_rel R M h).homology_exact₂ n) x).1 hx
    exact (congrArg _ (h₁.elim y 0)).trans (map_zero _)
  · intro x
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((shortExact_rel R M h).homology_exact₃ n (n + 1) rfl) x).1 (h₂.elim _ _)

end RelMatching

end TopComb.JoinComplex
