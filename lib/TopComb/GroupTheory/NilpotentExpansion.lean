module

public import TopComb.GroupTheory.EffectiveTest
public import TopComb.GroupTheory.AdamsDetection

/-!
# Integral expansion from unit detecting pairs

Each nontrivial Adams orbit is isolated by its own pair of subgroups. The difference
on that pair reads off the coefficient of the orbit table. The remaining constant term
is the value on the whole group. Indexing by the pairs themselves avoids any choice
of representatives in the statement of the expansion.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti CategoryTheory Adams
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {k : Type*} [Field k] [CharZero k] {p : ℕ}

/-- A detecting pair for a nontrivial orbit isolates its basis vector with coefficient one. -/
private theorem orbit_pair
    (ht : ∀ (V : FDRep k G) [Simple V], V.ρ.ker ≠ ⊤ → HasTest p 1 V)
    (i : OrbitRep k G) (hi : orbitTable i ⊤ = 0) :
    ∃ q : Subgroup G × Subgroup G, q.1 ≤ q.2 ∧ q.1.relIndex q.2 = p ∧
      orbitTable i q.1 - orbitTable i q.2 = 1 ∧
      ∀ j : OrbitRep k G, orbitTable j q.1 ≠ orbitTable j q.2 → j = i := by
  obtain ⟨V, hV, hv⟩ := orbitTable_simple i
  change orbitTable i = table V at hv
  have hn : V.ρ.ker ≠ ⊤ := by
    intro he
    rw [hv, table_trivial V he] at hi
    contradiction
  obtain ⟨H, K, _, hle, hidx, _, hdrop, hdet⟩ := ht V hn
  refine ⟨(H, K), hle, hidx, by rw [hv]; exact hdrop, fun j hj => ?_⟩
  obtain ⟨U, hU, hu⟩ := orbitTable_simple j
  change orbitTable j = table U at hu
  rw [hu] at hj
  exact orbitTable_injective (hu.trans ((hdet U hj).trans hv.symm))

/-- A formula for evaluation on every Adams basis vector extends to the integral image. -/
private theorem expand_orbit_linear
    (s : Finset (Subgroup G × Subgroup G)) (w : (Subgroup G × Subgroup G) → Subgroup G → ℤ)
    (h : ∀ (j : OrbitRep k G) (H : Subgroup G),
      orbitTable j H = orbitTable j ⊤ +
        ∑ i ∈ s, w i H * (orbitTable j i.1 - orbitTable j i.2))
    (f : Subgroup G → ℤ) (hf : f ∈ dimensions k G) (H : Subgroup G) :
    f H = f ⊤ + ∑ i ∈ s, w i H * (f i.1 - f i.2) := by
  let proj (L : Subgroup G) := LinearMap.proj (R := ℤ) (φ := fun _ : Subgroup G => ℤ) L
  let χ := proj ⊤ + ∑ i ∈ s, w i H • (proj i.1 - proj i.2)
  have he (a : Subgroup G → ℤ) : χ a = a ⊤ + ∑ i ∈ s, w i H * (a i.1 - a i.2) := by
    simp only [χ, proj, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.proj_apply, smul_eq_mul]
  let y : dimensions k G := ⟨f, hf⟩
  have hy : ∑ i ∈ (orbitBasis.repr y).support, orbitBasis.repr y i • orbitTable i = f :=
    orbitTable_expansion y
  change proj H f = _
  rw [← he f, ← hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, he]
  exact congrArg (orbitBasis.repr y i • ·) (h i H)

/-- Unit tests on simple representations yield an integral expansion by subgroup pairs.
Each weight is an actual orbit table and the coefficient of the trivial orbit is `f ⊤`. -/
theorem expansion_of_tests
    (ht : ∀ (V : FDRep k G) [Simple V], V.ρ.ker ≠ ⊤ → HasTest p 1 V) :
    ∃ (s : Finset (Subgroup G × Subgroup G))
      (w : (Subgroup G × Subgroup G) → (Subgroup G → ℤ)),
      (∀ i ∈ s, i.1 ≤ i.2 ∧ i.1.relIndex i.2 = p ∧ w i ∈ dimensions k G) ∧
      ∀ f ∈ dimensions k G, ∀ H, f H = f ⊤ + ∑ i ∈ s, w i H * (f i.1 - f i.2) := by
  let I := {j : OrbitRep k G // orbitTable j ⊤ = 0}
  choose q hle hidx hdrop hdet using fun i : I => orbit_pair ht i.val i.property
  have hq : Function.Injective q := by
    intro i j e
    have hne : orbitTable i.val (q j).1 ≠ orbitTable i.val (q j).2 := by
      rw [← e]
      exact sub_ne_zero.mp ((hdrop i).trans_ne one_ne_zero)
    exact Subtype.ext (hdet j _ hne)
  let w := Function.extend q (fun i => orbitTable i.val) 0
  have hw (i : I) : w (q i) = orbitTable i.val := hq.extend_apply _ _ i
  let s := (Set.range q).toFinite.toFinset
  have hs (a) : a ∈ s ↔ ∃ i, q i = a := Set.Finite.mem_toFinset _
  refine ⟨s, w, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := (hs a).mp ha
    exact ⟨hle i, hidx i, (hw i).symm ▸ (orbitDim i.val).property⟩
  · apply expand_orbit_linear s w
    intro j H
    by_cases hj : orbitTable j ⊤ = 0
    · let i : I := ⟨j, hj⟩
      have hi : q i ∈ s := (hs _).2 ⟨i, rfl⟩
      rw [Finset.sum_eq_single_of_mem (q i) hi]
      · rw [hj, zero_add, hw i, show orbitTable j (q i).1 - orbitTable j (q i).2 = 1
          from hdrop i, mul_one]
      · intro a ha hne
        obtain ⟨l, rfl⟩ := (hs a).mp ha
        have he : orbitTable j (q l).1 = orbitTable j (q l).2 := by
          by_contra h
          exact hne (congrArg q (show l = i from Subtype.ext (hdet l j h).symm))
        rw [he, sub_self, mul_zero]
    · obtain ⟨V, hV, hv⟩ := orbitTable_simple j
      change orbitTable j = table V at hv
      have hker : V.ρ.ker = ⊤ := by
        by_contra hn
        exact hj ((congrFun hv ⊤).trans (table_zero_normal V ⊤ (fun h => hn (top_unique h))))
      simp [hv, table_trivial V hker]

end TopComb.BorelSmith
