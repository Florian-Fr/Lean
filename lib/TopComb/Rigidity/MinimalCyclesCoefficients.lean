module

public import TopComb.CohenMacaulay.Homology
public import TopComb.PosetFibers.HomologySwap
public import TopComb.Rigidity.MinimalCycles

/-!
# Minimal cycles with coefficients in a ring and Fogelsanger's theorem

Chains are the set-indexed chains `Finset V →₀ R` of `TopComb.SetChain` over a commutative ring `R`,
with the boundary operator `bd R`. A *subchain* of a chain `c` is a chain whose coefficient at each
set is `0` or the coefficient of `c`.

* `TopComb.Rigidity.IsSubchain z c`: `z` is a subchain of `c`.
* `TopComb.Rigidity.IsMinimalCycleChain R d c`: `c` is a *minimal cycle* on sets with `d` elements:
  a nonzero cycle whose only subchains that are cycles are `0` and `c`.
* `TopComb.Rigidity.mem_span_isMinimalCycleChain`: every cycle is a sum of subchains that are
  minimal cycles.
* `TopComb.Rigidity.contractChain R u v`: the chain map of the contraction of the edge `uv` to `v`,
  with the values `TopComb.Rigidity.contractChain_apply_of_mem_of_notMem`.
* `TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid`: **Fogelsanger's theorem**: for `d ≥ 3`
  the graph of a minimal cycle on sets with `d` elements with coefficients in any commutative ring
  is generically `d`-rigid over every infinite field.

For the coefficients `ZMod 2` see `TopComb.Rigidity.IsMinimalCycle.genericallyRigid`.

## References

* A. Fogelsanger, *The generic rigidity of minimal cycles*, Ph.D. thesis, Cornell University, 1988.
* E. Nevo, *Rigidity and the lower bound theorem for doubly Cohen–Macaulay complexes*,
  arXiv:math/0505334.
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain Filter

namespace TopComb.Rigidity

variable {V R : Type*} [CommRing R]

/-! ### Subchains -/

/-- A **subchain** of a chain `c`: each coefficient is `0` or the coefficient of `c`. -/
def IsSubchain (z c : Finset V →₀ R) : Prop := ∀ s, z s ≠ 0 → z s = c s

theorem IsSubchain.support_subset {z c : Finset V →₀ R} (h : IsSubchain z c) :
    z.support ⊆ c.support := fun s hs => by
  rw [Finsupp.mem_support_iff] at hs ⊢
  rwa [← h s hs]

theorem IsSubchain.trans {y z c : Finset V →₀ R} (h : IsSubchain y z) (h' : IsSubchain z c) :
    IsSubchain y c := fun s hs => (h s hs).trans (h' s (h s hs ▸ hs))

theorem isSubchain_refl (c : Finset V →₀ R) : IsSubchain c c := fun _ _ => rfl

theorem isSubchain_filter (c : Finset V →₀ R) (P : Finset V → Prop) [DecidablePred P] :
    IsSubchain (c.filter P) c := fun s hs => by
  rw [Finsupp.filter_apply] at hs ⊢
  split_ifs at hs ⊢ with h
  · rfl
  · exact absurd rfl hs

theorem IsSubchain.sub {z c : Finset V →₀ R} (h : IsSubchain z c) : IsSubchain (c - z) c :=
  fun s hs => by
    rw [Finsupp.sub_apply] at hs ⊢
    by_cases hz : z s = 0
    · rw [hz, sub_zero]
    · rw [h s hz, sub_self] at hs
      exact absurd rfl hs

/-- A subchain that is not the whole chain has a smaller support. -/
theorem IsSubchain.card_support_lt {z c : Finset V →₀ R} (h : IsSubchain z c) (hne : z ≠ c) :
    z.support.card < c.support.card := by
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hne
  have hz : z s = 0 := by_contra fun h' => hs (h s h')
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.support_subset, fun h' => ?_⟩)
  have h1 : s ∈ c.support := Finsupp.mem_support_iff.mpr fun h0 => hs (hz.trans h0.symm)
  exact Finsupp.mem_support_iff.mp (h' ▸ h1) hz

/-! ### Minimal cycles -/

variable [LinearOrder V] {d : ℕ}

/-- A **minimal cycle** on sets with `d` elements with coefficients in `R` (A. Fogelsanger): a
nonzero cycle `c` whose only subchains that are cycles are `0` and `c`. -/
structure IsMinimalCycleChain (R : Type*) [CommRing R] (d : ℕ) (c : Finset V →₀ R) : Prop where
  ne_zero : c ≠ 0
  card_eq : ∀ s ∈ c.support, s.card = d
  bd_eq_zero : bd R c = 0
  eq_of_subchain : ∀ z : Finset V →₀ R, IsSubchain z c → bd R z = 0 → z ≠ 0 → z = c

/-- Every cycle is a sum of subchains that are minimal cycles. -/
theorem mem_span_isMinimalCycleChain (c : Finset V →₀ R) (hd : ∀ s ∈ c.support, s.card = d)
    (hc : bd R c = 0) :
    c ∈ Submodule.span R {z | IsMinimalCycleChain R d z ∧ IsSubchain z c} := by
  induction hn : c.support.card using Nat.strong_induction_on generalizing c with | _ n ih => ?_
  subst hn
  by_cases h0 : c = 0
  · rw [h0]
    exact zero_mem _
  by_cases hmin : ∀ z : Finset V →₀ R, IsSubchain z c → bd R z = 0 → z ≠ 0 → z = c
  · exact Submodule.subset_span ⟨⟨h0, hd, hc, hmin⟩, isSubchain_refl c⟩
  push Not at hmin
  obtain ⟨z, hzc, hbz, hz0, hne⟩ := hmin
  have key : ∀ y : Finset V →₀ R, IsSubchain y c → y ≠ c → bd R y = 0 →
      y ∈ Submodule.span R {z | IsMinimalCycleChain R d z ∧ IsSubchain z c} := by
    intro y hy hyc hby
    have hle : {z | IsMinimalCycleChain R d z ∧ IsSubchain z y} ⊆
        {z | IsMinimalCycleChain R d z ∧ IsSubchain z c} := fun w hw => ⟨hw.1, hw.2.trans hy⟩
    exact Submodule.span_mono hle
      (ih _ (hy.card_support_lt hyc) y (fun s hs => hd s (hy.support_subset hs)) hby rfl)
  have h1 := key _ hzc.sub (fun h => hz0 (by simpa using h)) (by rw [map_sub, hc, hbz, sub_zero])
  have := add_mem h1 (key z hzc hne hbz)
  rwa [sub_add_cancel] at this

/-- A nonzero cycle has a subchain that is a minimal cycle and does not vanish at a given set of the
support. -/
theorem exists_isMinimalCycleChain (c : Finset V →₀ R) (hd : ∀ s ∈ c.support, s.card = d)
    (hc : bd R c = 0) {s : Finset V} (hs : s ∈ c.support) :
    ∃ z, IsMinimalCycleChain R d z ∧ IsSubchain z c ∧ s ∈ z.support := by
  by_contra hcon
  push Not at hcon
  have hle : Submodule.span R {z | IsMinimalCycleChain R d z ∧ IsSubchain z c} ≤
      LinearMap.ker (Finsupp.lapply (R := R) s) :=
    Submodule.span_le.mpr fun z hz => Finsupp.notMem_support_iff.mp (hcon z hz.1 hz.2)
  exact Finsupp.mem_support_iff.mp hs (hle (mem_span_isMinimalCycleChain c hd hc))

/-! ### The support of the boundary -/

theorem exists_of_bd_ne_zero {c : Finset V →₀ R} {r : Finset V} (h : r ∈ (bd R c).support) :
    ∃ s ∈ c.support, ∃ w ∈ s, s.erase w = r := by
  rw [Finsupp.mem_support_iff, bd, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, bdFace_apply, smul_eq_mul] at h
  obtain ⟨w, hw, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨s, hs, w, hw, by
    by_contra h'
    exact h (ite_eq_right h')⟩

/-- The boundary of a chain on sets that contain `u`, at a set `r` that does not contain `u`. -/
theorem bd_apply_of_forall_mem {u : V} {c : Finset V →₀ R} (hc : ∀ s, c s ≠ 0 → u ∈ s)
    {r : Finset V} (hr : u ∉ r) : bd R c r = sgn R (insert u r) u * c (insert u r) := by
  have h := cone_apply_insert R hr (bd R c)
  rw [cone_bd_of_forall_mem hc] at h
  rw [h, ← mul_assoc, sgn_sq, one_mul]

/-- In a cycle a face of codimension one of a face `s` lies in a further face. -/
theorem exists_ne_of_cycle {c : Finset V →₀ R} (hc : bd R c = 0) {s : Finset V}
    (hs : s ∈ c.support) {w : V} (hw : w ∈ s) :
    ∃ s' ∈ c.support, s' ≠ s ∧ ∃ w' ∈ s', s'.erase w' = s.erase w := by
  have h : bd R (c - single s (c s)) (s.erase w) ≠ 0 := by
    rw [map_sub, hc, zero_sub, Finsupp.neg_apply, neg_ne_zero,
      bd_apply_of_forall_mem (u := w) (fun t ht => ?_) (Finset.notMem_erase w s),
      Finset.insert_erase hw, Finsupp.single_eq_same]
    · intro h
      have := congrArg (sgn R s w * ·) h
      rw [← mul_assoc, sgn_sq, one_mul, mul_zero] at this
      exact Finsupp.mem_support_iff.mp hs this
    · by_contra hwt
      exact ht (Finsupp.single_eq_of_ne fun h => hwt (h ▸ hw))
  obtain ⟨s', hs', w', hw', h'⟩ := exists_of_bd_ne_zero (Finsupp.mem_support_iff.mpr h)
  have hne : s' ≠ s := by
    rintro rfl
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self] at hs'
    exact hs' rfl
  refine ⟨s', ?_, hne, w', hw', h'⟩
  rwa [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero,
    ← Finsupp.mem_support_iff] at hs'

/-! ### The contraction of an edge -/

/-- The chain homotopy of the contraction of the edge `uv` to `v`: the cone with apex `v` over the
part of a chain on the sets that contain `u`. -/
noncomputable def contractHomotopy (R : Type*) [CommRing R] (u v : V) :
    (Finset V →₀ R) →ₗ[R] (Finset V →₀ R) := cone R v ∘ₗ (LinearMap.id - dropVertex R u)

/-- The chain map of the contraction of the edge `uv` to `v`. -/
noncomputable def contractChain (R : Type*) [CommRing R] (u v : V) :
    (Finset V →₀ R) →ₗ[R] (Finset V →₀ R) :=
  LinearMap.id - (bd R ∘ₗ contractHomotopy R u v + contractHomotopy R u v ∘ₗ bd R)

variable {u v : V}

theorem contractHomotopy_apply (c : Finset V →₀ R) :
    contractHomotopy R u v c = cone R v (c - dropVertex R u c) := rfl

/-- **The homotopy formula** `c = f# c + ∂ η c + η ∂ c` for the contraction `f` of an edge. -/
theorem contractChain_eq (c : Finset V →₀ R) :
    contractChain R u v c =
      c - (bd R (contractHomotopy R u v c) + contractHomotopy R u v (bd R c)) := rfl

theorem bd_contractChain (c : Finset V →₀ R) :
    bd R (contractChain R u v c) = contractChain R u v (bd R c) := by
  rw [contractChain_eq, contractChain_eq, map_sub, map_add, bd_bd, bd_bd, map_zero, zero_add,
    add_zero]

theorem exists_of_contractHomotopy_ne_zero {c : Finset V →₀ R} {t : Finset V}
    (h : contractHomotopy R u v c t ≠ 0) :
    ∃ s ∈ c.support, u ∈ s ∧ v ∉ s ∧ t = insert v s := by
  obtain ⟨s, hs, hv, rfl⟩ := exists_of_cone_apply_ne_zero R h
  have hu := mem_of_sub_dropVertex s hs
  change (c - dropVertex R u c) s ≠ 0 at hs
  rw [Finsupp.sub_apply, dropVertex_apply, ite_eq_left hu, sub_zero] at hs
  exact ⟨s, Finsupp.mem_support_iff.mpr hs, hu, hv, rfl⟩

theorem contractChain_eq_add_cone (c : Finset V →₀ R) :
    contractChain R u v c = dropVertex R u c + cone R v
      (bd R (c - dropVertex R u c) - (bd R c - dropVertex R u (bd R c))) := by
  rw [contractChain_eq, contractHomotopy_apply, contractHomotopy_apply, bd_cone_eq,
    map_sub (cone R v) (bd R (c - dropVertex R u c))]
  abel

theorem cone_apply_of_notMem {c : Finset V →₀ R} {t : Finset V} (hv : v ∉ t) :
    cone R v c t = 0 := by
  by_contra h
  obtain ⟨s, -, -, rfl⟩ := exists_of_cone_apply_ne_zero R h
  exact hv (Finset.mem_insert_self v s)

/-- The value of the contraction at a set that contains neither `u` nor `v`. -/
theorem contractChain_apply_of_notMem (c : Finset V →₀ R) {t : Finset V} (hu : u ∉ t)
    (hv : v ∉ t) : contractChain R u v c t = c t := by
  rw [contractChain_eq_add_cone, Finsupp.add_apply, cone_apply_of_notMem hv, add_zero,
    dropVertex_apply, ite_eq_right hu]

/-- The contraction vanishes at the sets that contain `u`. -/
theorem contractChain_apply_of_mem (c : Finset V →₀ R) {t : Finset V} (hu : u ∈ t) (huv : u ≠ v) :
    contractChain R u v c t = 0 := by
  rw [contractChain_eq_add_cone, Finsupp.add_apply, dropVertex_apply, ite_eq_left hu, zero_add]
  by_cases hv : v ∈ t
  · have hu' : u ∈ t.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
    have h1 : bd R (dropVertex R u c) (t.erase v) = 0 := by
      by_contra h
      refine avoids_bd R (v := u) (fun s hs hus => hs ?_) _ h hu'
      rw [dropVertex_apply, ite_eq_left hus]
    have h2 := cone_apply_insert R (Finset.notMem_erase v t)
      (bd R (c - dropVertex R u c) - (bd R c - dropVertex R u (bd R c)))
    rw [Finset.insert_erase hv] at h2
    rw [h2, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.sub_apply, dropVertex_apply,
      ite_eq_left hu', h1, sub_self, mul_zero]
  · exact cone_apply_of_notMem hv

/-- The value of the contraction at a set `t` that contains `v` and not `u`: the coefficient at `t`
plus the coefficient at `t - v + u` with a sign. -/
theorem contractChain_apply_of_mem_of_notMem (c : Finset V →₀ R) {t : Finset V} (hu : u ∉ t)
    (hv : v ∈ t) : contractChain R u v c t =
      c t + sgn R t v * (sgn R (insert u (t.erase v)) u * c (insert u (t.erase v))) := by
  have hu' : u ∉ t.erase v := fun h => hu (Finset.mem_of_mem_erase h)
  have h2 := cone_apply_insert R (Finset.notMem_erase v t)
    (bd R (c - dropVertex R u c) - (bd R c - dropVertex R u (bd R c)))
  rw [Finset.insert_erase hv] at h2
  rw [contractChain_eq_add_cone, Finsupp.add_apply, dropVertex_apply, ite_eq_right hu, h2,
    Finsupp.sub_apply, Finsupp.sub_apply (bd R c), dropVertex_apply, ite_eq_right hu', sub_self,
    sub_zero, bd_apply_of_forall_mem mem_of_sub_dropVertex hu', Finsupp.sub_apply,
    dropVertex_apply, ite_eq_left (Finset.mem_insert_self _ _), sub_zero]

theorem sgn_mul_ne_zero {s : Finset V} {w : V} {a : R} : sgn R s w * a ≠ 0 ↔ a ≠ 0 := by
  refine ⟨right_ne_zero_of_mul, fun h h' => h ?_⟩
  rw [← one_mul a, ← sgn_sq R s w, mul_assoc, h', mul_zero]

/-- The contraction fixes the chains on sets that do not contain `u`. -/
theorem contractChain_eq_self {c : Finset V →₀ R} (huv : u ≠ v) (h : ∀ s ∈ c.support, u ∉ s) :
    contractChain R u v c = c := by
  have h0 : ∀ s, u ∈ s → c s = 0 := fun s hs => by_contra fun h' =>
    h s (Finsupp.mem_support_iff.mpr h') hs
  ext t
  by_cases hu : u ∈ t
  · rw [contractChain_apply_of_mem c hu huv, h0 t hu]
  by_cases hv : v ∈ t
  · rw [contractChain_apply_of_mem_of_notMem c hu hv, h0 _ (Finset.mem_insert_self _ _), mul_zero,
      mul_zero, add_zero]
  · exact contractChain_apply_of_notMem c hu hv

/-- The contraction vanishes on the image of the chain homotopy. -/
theorem contractChain_contractHomotopy (huv : u ≠ v) (c : Finset V →₀ R) :
    contractChain R u v (contractHomotopy R u v c) = 0 := by
  have h0 : ∀ t, ¬ (u ∈ t ∧ v ∈ t) → contractHomotopy R u v c t = 0 := fun t ht => by
    by_contra h
    obtain ⟨s, -, hu, -, rfl⟩ := exists_of_contractHomotopy_ne_zero h
    exact ht ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self v s⟩
  ext t
  by_cases hu : u ∈ t
  · exact contractChain_apply_of_mem _ hu huv
  by_cases hv : v ∈ t
  · rw [contractChain_apply_of_mem_of_notMem _ hu hv, h0 t fun h => hu h.1, h0, mul_zero, mul_zero,
      add_zero]
    · rfl
    · rintro ⟨-, h⟩
      exact Finset.notMem_erase v t ((Finset.mem_insert.mp h).resolve_left huv.symm)
  · rw [contractChain_apply_of_notMem _ hu hv, h0 t fun h => hu h.1]
    rfl

theorem insert_erase_insert_erase {t : Finset V} (hu : u ∉ t) (hv : v ∈ t) :
    insert v ((insert u (t.erase v)).erase u) = t := by
  rw [Finset.erase_insert fun h => hu (Finset.mem_of_mem_erase h), Finset.insert_erase hv]

/-- The sets of a contracted chain are images of sets of the chain. -/
theorem exists_of_contractChain_ne_zero (huv : u ≠ v) {c : Finset V →₀ R} {t : Finset V}
    (h : t ∈ (contractChain R u v c).support) :
    ∃ s ∈ c.support, ¬ (u ∈ s ∧ v ∈ s) ∧ s.image (contractVertex u v) = t := by
  rw [Finsupp.mem_support_iff] at h
  have hu : u ∉ t := fun hu => h (contractChain_apply_of_mem c hu huv)
  by_cases h1 : c t = 0
  · by_cases hv : v ∈ t
    · rw [contractChain_apply_of_mem_of_notMem c hu hv, h1, zero_add, sgn_mul_ne_zero,
        sgn_mul_ne_zero] at h
      refine ⟨_, Finsupp.mem_support_iff.mpr h, fun h' => ?_, ?_⟩
      · exact Finset.notMem_erase v t ((Finset.mem_insert.mp h'.2).resolve_left huv.symm)
      · rw [image_contractVertex_of_mem (Finset.mem_insert_self _ _),
          insert_erase_insert_erase hu hv]
    · rw [contractChain_apply_of_notMem c hu hv] at h
      exact absurd h1 h
  · exact ⟨t, Finsupp.mem_support_iff.mpr h1, fun h' => hu h'.1,
      image_contractVertex_of_notMem hu⟩

/-- If the contraction of `c` is zero, the sets of `c` that contain `u` but not `v` occur in pairs
with the sets that contain `v` instead of `u`. -/
theorem insert_erase_mem_support_of_contractChain (huv : u ≠ v) {c : Finset V →₀ R}
    (hc : contractChain R u v c = 0) {s : Finset V} (hs : s ∈ c.support) (hu : u ∈ s)
    (hv : v ∉ s) : insert v (s.erase u) ∈ c.support := by
  rw [Finsupp.mem_support_iff]
  intro h0
  have hv' : v ∉ s.erase u := fun h => hv (Finset.mem_of_mem_erase h)
  have h := contractChain_apply_of_mem_of_notMem c (u := u) (v := v) (t := insert v (s.erase u))
    (fun h => Finset.notMem_erase u s ((Finset.mem_insert.mp h).resolve_left huv))
    (Finset.mem_insert_self _ _)
  rw [hc, h0, zero_add, Finset.erase_insert hv', Finset.insert_erase hu, Finsupp.zero_apply] at h
  exact sgn_mul_ne_zero.mpr (sgn_mul_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)) h.symm

/-! ### Lifts -/

/-- The cycle `z` is a *lift* of the cycle `c` along the contraction of the edge `uv` of `x`: its
contraction is `c`, its graph is contained in the graph of `x`, its sets are sets of `x` or contain
`u` and `v`, and there is a set of the second kind. -/
structure IsCycleLift (d : ℕ) (x : Finset V →₀ R) (u v : V) (c z : Finset V →₀ R) : Prop where
  bd_eq_zero : bd R z = 0
  card_eq : ∀ s ∈ z.support, s.card = d
  contract_eq : contractChain R u v z = c
  mem_or : ∀ s ∈ z.support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s)
  image_mem : ∀ s ∈ z.support, ¬ (u ∈ s ∧ v ∈ s) → s.image (contractVertex u v) ∈ c.support
  adj : ∀ s ∈ z.support, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (facetGraph (x.support : Set (Finset V))).Adj a b
  exists_mem : ∃ s ∈ z.support, u ∈ s ∧ v ∈ s

variable {x c z : Finset V →₀ R}

/-- Each subchain of the contraction of a minimal cycle that is a cycle has a lift. -/
theorem exists_isCycleLift (hx : IsMinimalCycleChain R d x) (huv : u ≠ v) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀) (hc0 : c ≠ 0) (hbc : bd R c = 0)
    (hcy : IsSubchain c (contractChain R u v x)) : ∃ z, IsCycleLift d x u v c z := by
  classical
  set G := facetGraph (x.support : Set (Finset V)) with hG
  have hGuv : G.Adj u v := ⟨huv, s₀, hs₀, hu₀, hv₀⟩
  set f := contractVertex u v with hf
  let E := x.filter fun s => s.image f ∈ c.support ∧ ¬ (u ∈ s ∧ v ∈ s)
  have hEsub : IsSubchain E x := isSubchain_filter _ _
  have hEx : E.support ⊆ x.support := hEsub.support_subset
  have hE : ∀ s ∈ E.support, s.image f ∈ c.support ∧ ¬ (u ∈ s ∧ v ∈ s) := fun s hs => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hs
    exact hs.2
  have huc : ∀ t ∈ c.support, u ∉ t := fun t ht hut =>
    Finsupp.mem_support_iff.mp (hcy.support_subset ht) (contractChain_apply_of_mem x hut huv)
  have hEa : ∀ t, u ∉ t → E t = if t ∈ c.support then x t else 0 := fun t hu => by
    simp only [E, Finsupp.filter_apply, hf, image_contractVertex_of_notMem hu, hu, false_and,
      not_false_eq_true, and_true]
  have hfE : contractChain R u v E = c := by
    ext t
    by_cases hu : u ∈ t
    · rw [contractChain_apply_of_mem E hu huv]
      exact (Finsupp.notMem_support_iff.mp fun h => huc t h hu).symm
    have hct : t ∈ c.support → c t = contractChain R u v x t := fun ht =>
      hcy t (Finsupp.mem_support_iff.mp ht)
    by_cases hv : v ∈ t
    · have hv' : ¬ (u ∈ insert u (t.erase v) ∧ v ∈ insert u (t.erase v)) := fun h =>
        Finset.notMem_erase v t ((Finset.mem_insert.mp h.2).resolve_left huv.symm)
      have h1 : E (insert u (t.erase v)) =
          if t ∈ c.support then x (insert u (t.erase v)) else 0 := by
        simp only [E, Finsupp.filter_apply, hf,
          image_contractVertex_of_mem (Finset.mem_insert_self u (t.erase v)),
          insert_erase_insert_erase hu hv, hv', not_false_eq_true, and_true]
      rw [contractChain_apply_of_mem_of_notMem E hu hv, hEa t hu, h1]
      by_cases ht : t ∈ c.support
      · rw [ite_eq_left ht, ite_eq_left ht, hct ht, contractChain_apply_of_mem_of_notMem x hu hv]
      · rw [ite_eq_right ht, ite_eq_right ht, mul_zero, mul_zero, add_zero,
          Finsupp.notMem_support_iff.mp ht]
    · rw [contractChain_apply_of_notMem E hu hv, hEa t hu]
      by_cases ht : t ∈ c.support
      · rw [ite_eq_left ht, hct ht, contractChain_apply_of_notMem x hu hv]
      · rw [ite_eq_right ht, Finsupp.notMem_support_iff.mp ht]
  let z₀ := E - contractHomotopy R u v (bd R E)
  have hz₀c : z₀ = c + bd R (contractHomotopy R u v E) := by
    have h1 := contractChain_eq (u := u) (v := v) E
    rw [hfE] at h1
    rw [h1, show z₀ = E - contractHomotopy R u v (bd R E) from rfl]
    abel
  have hbz : bd R z₀ = 0 := by rw [hz₀c, map_add, bd_bd, hbc, add_zero]
  have hfz : contractChain R u v z₀ = c := by
    rw [hz₀c, map_add, ← bd_contractChain, contractChain_contractHomotopy huv, map_zero, add_zero]
    exact contractChain_eq_self huv huc
  -- the sets of `z₀`
  have hbE : contractChain R u v (bd R E) = 0 := by rw [← bd_contractChain, hfE, hbc]
  have hzs : ∀ s ∈ z₀.support, s ∈ E.support ∨ ∃ r ∈ (bd R E).support, u ∈ r ∧ v ∉ r ∧
      s = insert v r := fun s hs => by
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h | h
    · exact .inl h
    · exact .inr (exists_of_contractHomotopy_ne_zero (Finsupp.mem_support_iff.mp h))
  refine ⟨z₀, hbz, fun s hs => ?_, hfz, fun s hs => ?_, fun s hs h => ?_, ?_, ?_⟩
  · rcases hzs s hs with h | ⟨r, hr, -, hvr, rfl⟩
    · exact hx.card_eq s (hEx h)
    · obtain ⟨t, ht, w, hw, rfl⟩ := exists_of_bd_ne_zero hr
      rw [Finset.card_insert_of_notMem hvr, Finset.card_erase_add_one hw, hx.card_eq t (hEx ht)]
  · rcases hzs s hs with h | ⟨r, -, hr, -, rfl⟩
    · exact .inl (hEx h)
    · exact .inr ⟨Finset.mem_insert_of_mem hr, Finset.mem_insert_self _ _⟩
  · rcases hzs s hs with h' | ⟨r, -, hr, -, rfl⟩
    · exact (hE s h').1
    · exact absurd ⟨Finset.mem_insert_of_mem hr, Finset.mem_insert_self _ _⟩ h
  · intro s hs a ha b hb hab
    rcases hzs s hs with h | ⟨r, hr, hur, hvr, rfl⟩
    · exact ⟨hab, s, hEx h, ha, hb⟩
    · obtain ⟨t, ht, w, hw, hwt⟩ := exists_of_bd_ne_zero hr
      obtain ⟨t', ht', w', hw', hwt'⟩ := exists_of_bd_ne_zero
        (insert_erase_mem_support_of_contractChain huv hbE hr hur hvr)
      have hrt : ∀ a ∈ r, a ∈ t := fun a ha => Finset.mem_of_mem_erase (hwt ▸ ha)
      have hrt' : ∀ a ∈ insert v (r.erase u), a ∈ t' := fun a ha =>
        Finset.mem_of_mem_erase (hwt' ▸ ha)
      have hvb : ∀ b ∈ r, b ≠ v → G.Adj v b := fun b hb hbv => by
        by_cases hbu : b = u
        · exact hbu ▸ hGuv.symm
        · exact ⟨hbv.symm, t', hEx ht', hrt' _ (Finset.mem_insert_self _ _),
            hrt' _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbu, hb⟩))⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hvb b ((Finset.mem_insert.mp hb).resolve_left hab.symm) hab.symm
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hvb a ha' hab).symm
        · exact ⟨hab, t, hEx ht, hrt a ha', hrt b hb'⟩
  · -- otherwise `E` is a cycle
    by_contra hcon
    push Not at hcon
    have h0 : contractHomotopy R u v (bd R E) = 0 := by
      ext s
      by_contra h
      obtain ⟨r, hr, hur, hvr, rfl⟩ := exists_of_contractHomotopy_ne_zero h
      have hs : E (insert v r) = 0 := by
        by_contra h'
        exact (hE _ (Finsupp.mem_support_iff.mpr h')).2
          ⟨Finset.mem_insert_of_mem hur, Finset.mem_insert_self _ _⟩
      refine hcon (insert v r) (Finsupp.mem_support_iff.mpr ?_) (Finset.mem_insert_of_mem hur)
        (Finset.mem_insert_self _ _)
      rw [Finsupp.sub_apply, hs, zero_sub, neg_ne_zero]
      exact h
    have hzE : z₀ = E := by
      rw [show z₀ = E - contractHomotopy R u v (bd R E) from rfl, h0, sub_zero]
    have hE0 : E ≠ 0 := fun h => hc0 (by rw [← hfE, h, map_zero])
    have := hx.eq_of_subchain E hEsub (hzE ▸ hbz) hE0
    exact (hE s₀ (this ▸ hs₀)).2 ⟨hu₀, hv₀⟩

/-- The vertices of a lift are the vertices of the cycle and `u`. -/
theorem IsCycleLift.vertexSet_eq (h : IsCycleLift d x u v c z) (huv : u ≠ v) :
    vertexSet (z.support : Set (Finset V)) = insert u (vertexSet (c.support : Set (Finset V))) := by
  ext a
  constructor
  · rintro ⟨s, hs, ha⟩
    by_cases hau : a = u
    · exact .inl hau
    refine .inr ?_
    by_cases hsuv : u ∈ s ∧ v ∈ s
    · -- exchange `u`
      obtain ⟨s', hs', hne, w, hw, hww⟩ := exists_ne_of_cycle h.bd_eq_zero hs hsuv.1
      have ha' : a ∈ s' := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hau, ha⟩)
      refine ⟨_, h.image_mem s' hs' fun h' => hne ?_, Finset.mem_image.mpr
        ⟨a, ha', contractVertex_of_ne hau⟩⟩
      have h1 : s ⊆ s' := fun b hb => by
        by_cases hbu : b = u
        · exact hbu ▸ h'.1
        · exact Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hbu, hb⟩)
      exact (Finset.eq_of_subset_of_card_le h1 (by
        rw [h.card_eq s hs, h.card_eq s' hs'])).symm
    · exact ⟨_, h.image_mem s hs hsuv, Finset.mem_image.mpr ⟨a, ha, contractVertex_of_ne hau⟩⟩
  · obtain ⟨s₁, hs₁, hu₁, hv₁⟩ := h.exists_mem
    rintro (rfl | ⟨t, ht, hat⟩)
    · exact ⟨s₁, hs₁, hu₁⟩
    · rw [← h.contract_eq] at ht
      obtain ⟨s, hs, -, rfl⟩ := exists_of_contractChain_ne_zero huv ht
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hat
      by_cases hbu : b = u
      · rw [hbu, contractVertex_self]
        exact ⟨s₁, hs₁, hv₁⟩
      · rw [contractVertex_of_ne hbu]
        exact ⟨s, hs, hb⟩

theorem IsCycleLift.facetGraph_le (h : IsCycleLift d x u v c z) {a b : V}
    (hab : (facetGraph (z.support : Set (Finset V))).Adj a b) :
    (facetGraph (x.support : Set (Finset V))).Adj a b := by
  obtain ⟨hab, s, hs, ha, hb⟩ := hab
  exact h.adj s hs a ha b hb hab

theorem IsCycleLift.vertexSet_subset (h : IsCycleLift d x u v c z) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) :
    vertexSet (z.support : Set (Finset V)) ⊆ vertexSet (x.support : Set (Finset V)) := by
  rintro a ⟨s, hs, ha⟩
  rcases h.mem_or s hs with h' | ⟨hu, -⟩
  · exact ⟨s, h', ha⟩
  · by_cases hau : a = u
    · exact hau ▸ ⟨s₀, hs₀, hu₀⟩
    · obtain ⟨-, t, ht, hat, -⟩ := h.adj s hs a ha u hu hau
      exact ⟨t, ht, hat⟩

theorem IsCycleLift.notMem_vertexSet (h : IsCycleLift d x u v c z) (huv : u ≠ v) :
    u ∉ vertexSet (c.support : Set (Finset V)) := fun ⟨_, ht, hut⟩ =>
  Finsupp.mem_support_iff.mp (h.contract_eq ▸ ht) (contractChain_apply_of_mem z hut huv)

/-- The edges of the contracted cycle come from edges of the lift. -/
theorem IsCycleLift.adj_or (h : IsCycleLift d x u v c z) (huv : u ≠ v) {a b : V}
    (hab : (facetGraph (c.support : Set (Finset V))).Adj a b) :
    (facetGraph (z.support : Set (Finset V))).Adj a b ∨
      (a = v ∧ (facetGraph (z.support : Set (Finset V))).Adj u b) ∨
      (b = v ∧ (facetGraph (z.support : Set (Finset V))).Adj a u) := by
  obtain ⟨hab, t, ht, hat, hbt⟩ := hab
  rw [← h.contract_eq] at ht
  obtain ⟨s, hs, -, rfl⟩ := exists_of_contractChain_ne_zero huv ht
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hat
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hbt
  by_cases hau : a' = u
  · by_cases hbu : b' = u
    · exact absurd (by rw [hau, hbu]) hab
    · subst hau
      rw [contractVertex_self, contractVertex_of_ne hbu] at hab ⊢
      exact .inr (.inl ⟨rfl, Ne.symm hbu, s, hs, ha', hb'⟩)
  · by_cases hbu : b' = u
    · subst hbu
      rw [contractVertex_self, contractVertex_of_ne hau] at hab ⊢
      exact .inr (.inr ⟨rfl, hau, s, hs, ha', hb'⟩)
    · rw [contractVertex_of_ne hau, contractVertex_of_ne hbu] at hab ⊢
      exact .inl ⟨hab, s, hs, ha', hb'⟩

/-- Two vertices `u ≠ v` of a set of a cycle on sets with `d ≥ 3` elements have at least `d - 1`
common neighbours. -/
theorem exists_commonNeighbors_of_cycle (hbz : bd R z = 0) (hcard : ∀ s ∈ z.support, s.card = d)
    (hd : 3 ≤ d) (huv : u ≠ v) {s₁ : Finset V} (hs₁ : s₁ ∈ z.support) (hu₁ : u ∈ s₁)
    (hv₁ : v ∈ s₁) :
    ∃ C : Finset V, d ≤ C.card + 1 ∧ ∀ c ∈ C, (facetGraph (z.support : Set (Finset V))).Adj c u ∧
      (facetGraph (z.support : Set (Finset V))).Adj c v := by
  obtain ⟨w, hw⟩ : ((s₁.erase u).erase v).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv₁⟩),
      Finset.card_erase_of_mem hu₁, hcard s₁ hs₁]
    omega
  obtain ⟨hwv, hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨s₂, hs₂, hne, w', hw', hww⟩ := exists_ne_of_cycle hbz hs₁ hw
  have hu₂ : u ∈ s₂ := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hwu.symm, hu₁⟩)
  have hv₂ : v ∈ s₂ := Finset.mem_of_mem_erase (hww ▸ Finset.mem_erase.mpr ⟨hwv.symm, hv₁⟩)
  refine ⟨((s₁ ∪ s₂).erase u).erase v, ?_, fun c hc => ?_⟩
  · have h1 : s₁.card < (s₁ ∪ s₂).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hne ?_⟩)
      have h2 : s₂ ⊆ s₁ := by rw [h]; exact Finset.subset_union_right
      exact Finset.eq_of_subset_of_card_le h2 (by rw [hcard s₁ hs₁, hcard s₂ hs₂])
    rw [hcard s₁ hs₁] at h1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_union_left _ hv₁⟩),
      Finset.card_erase_of_mem (Finset.mem_union_left _ hu₁)]
    omega
  · obtain ⟨hcv, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨hcu, hc⟩ := Finset.mem_erase.mp hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨⟨hcu, s₁, hs₁, hc, hu₁⟩, hcv, s₁, hs₁, hc, hv₁⟩
    · exact ⟨⟨hcu, s₂, hs₂, hc, hu₂⟩, hcv, s₂, hs₂, hc, hv₂⟩

/-! ### The decomposition of a minimal cycle -/

/-- If the sets `s` and `s - u + v` belong to the family `F`, and `uv` is an edge, then the vertices
of `s ∪ {v}` are pairwise adjacent. -/
theorem facetGraph_adj_of_mem_insert {F : Set (Finset V)} {s₀ : Finset V} (hs₀ : s₀ ∈ F)
    (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀) {s : Finset V} (hs : s ∈ F) (hvs : v ∉ s)
    (hs' : insert v (s.erase u) ∈ F) {a b : V} (ha : a ∈ insert v s) (hb : b ∈ insert v s)
    (hab : a ≠ b) : (facetGraph F).Adj a b := by
  have hvb : ∀ b ∈ s, (facetGraph F).Adj v b := fun b hb => by
    have hbv : v ≠ b := (ne_of_mem_of_not_mem hb hvs).symm
    by_cases hbu : b = u
    · exact ⟨hbv, s₀, hs₀, hv₀, hbu ▸ hu₀⟩
    · exact ⟨hbv, _, hs', Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbu, hb⟩)⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact hvb b ((Finset.mem_insert.mp hb).resolve_left hab.symm)
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hvb a ha').symm
    · exact ⟨hab, s, hs, ha', hb'⟩

/-- **The decomposition of a minimal cycle** along the edge `uv`: it is a linear combination of
lifts of minimal cycles in the contraction and of boundaries of simplices with vertex sets
`s ∪ {v}`, where `s` and `s - u + v` are sets of the cycle. -/
theorem mem_span_cycleLifts (hx : IsMinimalCycleChain R d x) (huv : u ≠ v) {s₀ : Finset V}
    (hs₀ : s₀ ∈ x.support) (hu₀ : u ∈ s₀) (hv₀ : v ∈ s₀) :
    x ∈ Submodule.span R ({z | ∃ c, IsMinimalCycleChain R d c ∧ IsCycleLift d x u v c z} ∪
      {z | ∃ s ∈ x.support, u ∈ s ∧ v ∉ s ∧ insert v (s.erase u) ∈ x.support ∧
        z = bdFace R (insert v s)}) := by
  classical
  set y := contractChain R u v x with hy
  set Z : Set (Finset V →₀ R) := {z | ∃ c, IsMinimalCycleChain R d c ∧ IsCycleLift d x u v c z} ∪
      {z | ∃ s ∈ x.support, u ∈ s ∧ v ∉ s ∧ insert v (s.erase u) ∈ x.support ∧
        z = bdFace R (insert v s)} with hZ
  have hby : bd R y = 0 := by rw [hy, bd_contractChain, hx.bd_eq_zero, map_zero]
  have hycard : ∀ t ∈ y.support, t.card = d := fun t ht => by
    obtain ⟨s, hs, h, rfl⟩ := exists_of_contractChain_ne_zero huv ht
    rw [Finset.card_image_of_injOn ((injOn_contractVertex_iff huv).mpr h), hx.card_eq s hs]
  -- a lift of the contracted cycle
  have hspan : ∀ w ∈ Submodule.span R {z | IsMinimalCycleChain R d z ∧ IsSubchain z y},
      ∃ z ∈ Submodule.span R Z, contractChain R u v z = w ∧
        ∀ s ∈ z.support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, map_zero _, fun s hs => by simp at hs⟩
    | mem c hc =>
      obtain ⟨z, hz⟩ := exists_isCycleLift hx huv hs₀ hu₀ hv₀ hc.1.ne_zero hc.1.bd_eq_zero hc.2
      exact ⟨z, Submodule.subset_span (.inl ⟨c, hc.1, hz⟩), hz.contract_eq, hz.mem_or⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, h1, h2, h3⟩ := ha
      obtain ⟨z', h1', h2', h3'⟩ := hb
      refine ⟨z + z', add_mem h1 h1', by rw [map_add, h2, h2'], fun s hs => ?_⟩
      rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
      · exact h3 s h
      · exact h3' s h
    | smul a c _ hc =>
      obtain ⟨z, h1, h2, h3⟩ := hc
      exact ⟨a • z, Submodule.smul_mem _ _ h1, by rw [map_smul, h2], fun s hs =>
        h3 s (Finsupp.support_smul hs)⟩
  obtain ⟨z, hzR, hfz, hzx⟩ := hspan y (mem_span_isMinimalCycleChain y hycard hby)
  -- the difference is a linear combination of boundaries of simplices
  have hbz : bd R z = 0 := by
    have hle : Submodule.span R Z ≤ LinearMap.ker (bd R) := Submodule.span_le.mpr fun z hz => by
      rcases hz with ⟨c, -, hz⟩ | ⟨s, -, -, -, -, rfl⟩
      · exact hz.bd_eq_zero
      · exact bd_bdFace _ _
    exact hle hzR
  have hD0 : contractChain R u v (x - z) = 0 := by rw [map_sub, hfz, ← hy, sub_self]
  have hD : x - z = bd R (contractHomotopy R u v (x - z)) := by
    have h := contractChain_eq (u := u) (v := v) (x - z)
    rw [hD0, map_sub (bd R) x z, hx.bd_eq_zero, hbz, sub_zero, map_zero, add_zero] at h
    exact sub_eq_zero.mp h.symm
  have hDx : ∀ s ∈ (x - z).support, s ∈ x.support ∨ (u ∈ s ∧ v ∈ s) := fun s hs => by
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h | h
    · exact .inl h
    · exact hzx s h
  have hDR : x - z ∈ Submodule.span R Z := by
    rw [hD, ← Finsupp.sum_single (contractHomotopy R u v (x - z)), Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun _ ht => ?_
    obtain ⟨s, hs, hu, hv, rfl⟩ :=
      exists_of_contractHomotopy_ne_zero (Finsupp.mem_support_iff.mp ht)
    rw [bd_single]
    refine Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨s,
      (hDx s hs).resolve_right fun h' => hv h'.2, hu, hv, ?_, rfl⟩))
    refine (hDx _ (insert_erase_mem_support_of_contractChain huv hD0 hs hu hv)).resolve_right
      fun h' => ?_
    exact Finset.notMem_erase u s ((Finset.mem_insert.mp h'.1).resolve_left huv)
  have := add_mem hDR hzR
  rwa [sub_add_cancel] at this

/-! ### Fogelsanger's theorem -/

variable {K : Type*} [Field K]

/-- **Gluing along a minimal cycle.** Let the minimal cycle `x` be a linear combination of cycles
from a family, such that for each cycle of the family the framework `p` is infinitesimally rigid on
a set `T` of vertices of `x` that contains the vertices of the cycle. If any `d` vertices are
affinely independent, `p` is infinitesimally rigid on the set of vertices of `x`. -/
theorem IsMinimalCycleChain.isRigidOn_of_mem_span {G : SimpleGraph V}
    (hx : IsMinimalCycleChain R d x) {p : V → Fin d → K}
    (hp : ∀ s : Finset V, s.card ≤ d + 1 → AffineIndependent K fun v : s => p v)
    {Z : Set (Finset V →₀ R)}
    (hZ : ∀ z ∈ Z, bd R z = 0 ∧ (∀ s ∈ z.support, s.card = d) ∧
      ∃ T : Set V, (∀ s ∈ z.support, (s : Set V) ⊆ T) ∧ T ⊆ vertexSet (x.support : Set (Finset V)) ∧
        IsRigidOn G T p)
    (h : x ∈ Submodule.span R Z) : IsRigidOn G (vertexSet (x.support : Set (Finset V))) p := by
  classical
  intro m hm
  -- the sets on which the motion agrees with a given trivial motion form a cycle
  let P : Matrix (Fin d) (Fin d) K → (Fin d → K) → Finset V → Prop := fun A b s =>
    ∀ w ∈ s, m w = A.mulVec (p w) + b
  have key : ∀ A ∈ alternatingMatrices d K, ∀ b, ∀ z ∈ Submodule.span R Z,
      bd R (z.filter (P A b)) = 0 := by
    intro A hA b z hz
    induction hz using Submodule.span_induction with
    | zero => rw [Finsupp.filter_zero, map_zero]
    | add y z _ _ hy hz => rw [Finsupp.filter_add, map_add, hy, hz, add_zero]
    | smul a z _ hz => rw [Finsupp.filter_smul, map_smul, hz, smul_zero]
    | mem z hz =>
      obtain ⟨hbz, hcard, T, hT, hTS, hrig⟩ := hZ z hz
      obtain ⟨A', hA', b', hb'⟩ := hrig m fun u hu v hv => hm u (hTS hu) v (hTS hv)
      by_cases hAA : A = A' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := hAA
        rw [(Finsupp.filter_eq_self_iff _ _).mpr, hbz]
        exact fun s hs w hw => hb' w (hT s (Finsupp.mem_support_iff.mpr hs) hw)
      · rw [(Finsupp.filter_eq_zero_iff _ _).mpr, map_zero]
        intro s hs
        by_contra hs0
        have hs' := Finsupp.mem_support_iff.mpr hs0
        obtain ⟨h1, h2⟩ := eq_zero_of_affineIndependent (hp s (by rw [hcard s hs']; omega))
          (by rw [Fintype.card_coe, hcard s hs']) (sub_mem hA hA') (b := b - b') fun i => by
            have h : A.mulVec (p i) + b = A'.mulVec (p i) + b' :=
              (hs i i.2).symm.trans (hb' _ (hT s hs' i.2))
            rw [Matrix.sub_mulVec, sub_add_sub_comm, h, sub_self]
        exact hAA ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  -- the trivial motion on the set `s₀`
  obtain ⟨z, hzR, hz₀⟩ : ∃ z ∈ Z, s₀ ∈ z.support := by
    by_contra hcon
    push Not at hcon
    have hle : Submodule.span R Z ≤ LinearMap.ker (Finsupp.lapply (R := R) s₀) :=
      Submodule.span_le.mpr fun z hz => Finsupp.notMem_support_iff.mp (hcon z hz)
    exact Finsupp.mem_support_iff.mp hs₀ (hle h)
  obtain ⟨-, -, T, hT, hTS, hrig⟩ := hZ z hzR
  obtain ⟨A, hA, b, hb⟩ := hrig m fun u hu v hv => hm u (hTS hu) v (hTS hv)
  have hP₀ : P A b s₀ := fun w hw => hb w (hT s₀ hz₀ hw)
  have hfil : x.filter (P A b) = x := by
    refine hx.eq_of_subchain _ (isSubchain_filter _ _) (key A hA b x h) fun h0 => ?_
    have := DFunLike.congr_fun h0 s₀
    rw [Finsupp.filter_apply_pos _ _ hP₀] at this
    exact Finsupp.mem_support_iff.mp hs₀ this
  refine ⟨A, hA, b, fun w hw => ?_⟩
  obtain ⟨s, hs, hws⟩ := hw
  exact (Finsupp.filter_eq_self_iff _ _).mp hfil s (Finsupp.mem_support_iff.mp hs) w hws

/-- Fogelsanger's theorem for finitely many vertices, see
`TopComb.Rigidity.IsMinimalCycleChain.genericallyRigid`. -/
theorem IsMinimalCycleChain.genericallyRigid_of_finite [Finite V] [Infinite K] (hd : 3 ≤ d)
    (hx : IsMinimalCycleChain R d x) :
    GenericallyRigid K d ((facetGraph (x.support : Set (Finset V))).induce
      (vertexSet (x.support : Set (Finset V)))) := by
  classical
  induction hn : (vertexSet (x.support : Set (Finset V))).ncard using Nat.strong_induction_on
    generalizing x with | _ n ih => ?_
  subst hn
  set G := facetGraph (x.support : Set (Finset V)) with hG
  set S := vertexSet (x.support : Set (Finset V)) with hS
  -- an edge `uv`
  obtain ⟨s₀, hs₀⟩ := Finsupp.support_nonempty_iff.mpr hx.ne_zero
  obtain ⟨u, hu₀, v, hv₀, huv⟩ : ∃ u ∈ s₀, ∃ v ∈ s₀, u ≠ v :=
    Finset.one_lt_card.mp (by rw [hx.card_eq s₀ hs₀]; omega)
  have hGuv : G.Adj u v := ⟨huv, s₀, hs₀, hu₀, hv₀⟩
  -- a framework that is rigid on all sets with generically rigid graphs
  have hev : ∀ᶠ p in genericFrameworks V d K, ∀ T : Set V, GenericallyRigid K d (G.induce T) →
      IsRigidOn G T p := eventually_all.mpr fun T => by
    by_cases hT : GenericallyRigid K d (G.induce T)
    · exact hT.eventually_isRigidOn.mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hT
  obtain ⟨p, hp1, hp2⟩ := (hev.and eventually_affineIndependent).exists
  refine (hx.isRigidOn_of_mem_span hp2 ?_
    (mem_span_cycleLifts hx huv hs₀ hu₀ hv₀)).genericallyRigid
  rintro z (⟨c, hc, hz⟩ | ⟨s, hs, hus, hvs, hs', rfl⟩)
  · -- the lifts
    have hzG := fun a b => hz.facetGraph_le (a := a) (b := b)
    have hVz := hz.vertexSet_subset hs₀ hu₀
    have hVeq := hz.vertexSet_eq huv
    have huW := hz.notMem_vertexSet huv
    refine ⟨hz.bd_eq_zero, hz.card_eq,
      vertexSet (z.support : Set (Finset V)), fun s hs a ha => ⟨s, hs, ha⟩, hVz, hp1 _ ?_⟩
    obtain ⟨s₁, hs₁, hu₁, hv₁⟩ := hz.exists_mem
    obtain ⟨C, hCd, hC⟩ :=
      exists_commonNeighbors_of_cycle hz.bd_eq_zero hz.card_eq hd huv hs₁ hu₁ hv₁
    have hvW : v ∈ vertexSet (c.support : Set (Finset V)) :=
      (hVeq.subset ⟨s₁, hs₁, hv₁⟩).resolve_left huv.symm
    have hlt : (vertexSet (c.support : Set (Finset V))).ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨fun a ha => hVz (hVeq ▸ .inr ha), fun h => huW (h ⟨s₀, hs₀, hu₀⟩)⟩
        (Set.toFinite _)
    rw [hVeq]
    refine GenericallyRigid.vertexSplitting_insert huW hvW hGuv (fun a ha => ?_) hCd
      (fun a ha => ⟨hzG _ _ (hC a ha).1, hzG _ _ (hC a ha).2⟩) (ih _ hlt hc rfl) fun a _ b _ hab =>
        (hz.adj_or huv hab).imp (hzG a b)
          (Or.imp (And.imp_right (hzG u b)) (And.imp_right (hzG a u)))
    obtain ⟨-, t, ht, hat, -⟩ := (hC a ha).1
    exact (hVeq.subset ⟨t, ht, hat⟩).resolve_left (hC a ha).1.1
  · -- the simplices
    have hcard : (insert v s).card = d + 1 := by
      rw [Finset.card_insert_of_notMem hvs, hx.card_eq s hs]
    have hface : ∀ t ∈ (bdFace R (insert v s)).support, t ⊆ insert v s ∧ t.card = d := by
      intro t ht
      rw [← bd_single_one] at ht
      obtain ⟨t', ht', w, hw, rfl⟩ := exists_of_bd_ne_zero ht
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht')
      exact ⟨Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hw, hcard,
        Nat.add_sub_cancel]⟩
    refine ⟨bd_bdFace _ _, fun t ht => (hface t ht).2, ((insert v s : Finset V) : Set V),
      fun t ht => Finset.coe_subset.mpr (hface t ht).1, fun a ha => ?_, hp1 _ ?_⟩
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨s₀, hs₀, hv₀⟩
      · exact ⟨s, hs, ha⟩
    · exact genericallyRigid_induce_of_isClique _ fun a ha b hb hab =>
        facetGraph_adj_of_mem_insert (F := (x.support : Set (Finset V))) hs₀ hu₀ hv₀ hs hvs hs'
          ha hb hab

/-- The chain map of a strictly increasing map does not change the coefficients. -/
theorem chainMap_apply_image {W : Type*} [LinearOrder W] {f : W → V} (hf : StrictMono f)
    (z : Finset W →₀ R) (s : Finset W) : chainMap R f z (s.image f) = z s := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single t a =>
    have h1 : ((t.sort (· ≤ ·)).map f).Pairwise (· < ·) :=
      (List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort t)).map f fun _ _ h => hf h
    have h2 : ((t.sort (· ≤ ·)).map f).toFinset = t.image f := by
      ext a
      simp
    rw [chainMap_single, oriented_of_pairwise R h1, h2, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hst : t = s
    · rw [hst, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hst),
        Finsupp.single_eq_of_ne fun h => hst (Finset.image_injective hf.injective h.symm)]

/-- **Fogelsanger's theorem** (A. Fogelsanger, *The generic rigidity of minimal cycles* (1988);
Theorem 2.2 in E. Nevo, arXiv:math/0505334), for coefficients in a commutative ring. For `d ≥ 3` the
graph of a minimal cycle on sets with `d` elements is generically `d`-rigid over every infinite
field. -/
theorem IsMinimalCycleChain.genericallyRigid [Infinite K] (hd : 3 ≤ d)
    (hx : IsMinimalCycleChain R d x) :
    GenericallyRigid K d ((facetGraph (x.support : Set (Finset V))).induce
      (vertexSet (x.support : Set (Finset V)))) := by
  classical
  -- the same chain on the finite set of its vertices
  let W := vertexSet (x.support : Set (Finset V))
  have : Finite W := finite_vertexSet x.support
  let f : W → V := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  have hinj : Function.Injective fun s : Finset W => s.image f :=
    Finset.image_injective hf.injective
  have hlift : ∀ s ∈ x.support, ∃ t : Finset W, t.image f = s := fun s hs =>
    ⟨s.subtype (· ∈ W), by
      ext a
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, f, exists_and_left,
        exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
      exact fun ha => ⟨s, hs, ha⟩⟩
  obtain ⟨y, -, hy⟩ := exists_chainMap_eq R hf.injective (S := Set.univ)
    (T := {s | s ∈ x.support}) (fun s hs => (hlift s hs).imp fun t ht => ⟨trivial, ht⟩)
    (n := d) (c := x) ((supp_iff R).mpr fun s hs =>
      ⟨Finsupp.mem_support_iff.mpr hs, hx.card_eq s (Finsupp.mem_support_iff.mpr hs)⟩)
  have hyx : ∀ s, y s = x (s.image f) := fun s => by rw [← hy, chainMap_apply_image hf]
  have hymem : ∀ s, s ∈ y.support ↔ s.image f ∈ x.support := fun s => by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hyx]
  have hymin : IsMinimalCycleChain R d y := by
    refine ⟨?_, fun s hs => ?_, ?_, fun z hz hbz hz0 => ?_⟩
    · rintro rfl
      exact hx.ne_zero (by rw [← hy, map_zero])
    · rw [← Finset.card_image_of_injective s hf.injective]
      exact hx.card_eq _ ((hymem s).mp hs)
    · refine chainMap_injective R hf.injective ?_
      rw [← bd_chainMap R hf.injective, hy, hx.bd_eq_zero, map_zero]
    · refine chainMap_injective R hf.injective ?_
      rw [hy]
      refine hx.eq_of_subchain _ (fun s hs => ?_) ?_ fun h => hz0 ?_
      · by_cases h : ∃ t : Finset W, t.image f = s
        · obtain ⟨t, rfl⟩ := h
          rw [chainMap_apply_image hf] at hs ⊢
          rw [hz t hs, hyx]
        · refine absurd ?_ hs
          rw [chainMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [Finsupp.smul_apply, oriented_apply_of_ne R fun h' => h ⟨t, ?_⟩, smul_zero]
          rw [h']
          ext a
          simp
      · rw [bd_chainMap R hf.injective, hbz, map_zero]
      · exact chainMap_injective R hf.injective (by rw [h, map_zero])
  have hmem : ∀ w : W, w ∈ vertexSet (y.support : Set (Finset W)) := by
    rintro ⟨a, s, hs, ha⟩
    obtain ⟨t, rfl⟩ := hlift s hs
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨t, (hymem t).mpr hs, hb⟩
  refine (hymin.genericallyRigid_of_finite (K := K) hd).of_equiv
    (Equiv.subtypeUnivEquiv hmem) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hab, s, hs, has, hbs⟩
  exact ⟨fun h => hab (Subtype.ext h), s.image f, (hymem s).mp hs,
    Finset.mem_image_of_mem f has, Finset.mem_image_of_mem f hbs⟩

end TopComb.Rigidity
