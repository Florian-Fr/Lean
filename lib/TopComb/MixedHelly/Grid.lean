module

public import TopComb.MixedHelly.Mixed
public import TopComb.MixedHelly.Fractional

/-! # Fractional Helly numbers of mixed spaces

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


open Piercing

private theorem lower {X E ι : Type*} [Nonempty X] [AddCommGroup E] [Module ℝ E]
    {f : X → E} [Fintype ι] (l : ι → E →ₗ[ℝ] ℝ)
    (hs : ∀ g : ι → ℕ, ∃ x, ∀ i, l i (f x) = g i) :
    (Fintype.card ι + 1 : ℕ) ≤ fractionalHellyNumber (geom f).sets := by
  classical
  let k := Fintype.card ι
  rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (ENat.natCast_ne_top _)]
  by_contra! hn
  change fractionalHellyNumber (geom f).sets ≤ (k : ℕ∞) at hn
  by_cases hk : k = 0
  · rw [hk] at hn
    obtain ⟨β,hβ,h⟩ := fractionalHellyNumber_le_iff.mp hn 1 one_pos
    have he : (∅ : Set X) ∈ (geom f).sets := by
      simpa using (trace_mem (f := f) (convex_empty : Convex ℝ (∅ : Set E)))
    obtain ⟨x,hx⟩ := h (n := 1) (fun _ => ∅) (fun _ => he) (by decide) (by
      have e : {s : Finset (Fin 1) | #s = 0 ∧ (⋂ _i ∈ s, (∅ : Set X)).Nonempty} = {∅} := by
        ext s
        simp only [Set.mem_ofPred_eq,card_eq_zero,Set.mem_singleton_iff]
        exact ⟨fun h => h.1,fun h => by subst s; simp⟩
      rw [e]; simp)
    simp at hx
    exact hβ.not_ge hx
  have hk' := Nat.pos_of_ne_zero hk
  obtain ⟨β,hβ,h⟩ := fractionalHellyNumber_le_iff.mp hn (1 / (k : ℝ)^k) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / β)
  have hm' : 0 < m := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / β) hm)
  let U (i : ι × Fin m) := {x : X | l i.1 (f x) = i.2.val}
  have hu (i) : U i ∈ (geom f).sets := trace_mem (convex_hyperplane (l i.1).isLinear _)
  let V := {s : Finset (ι × Fin m) | #s = k ∧ (⋂ i ∈ s, U i).Nonempty}
  let J (g : ι → Fin m) := univ.image (fun i => (i,g i))
  have hj : Function.Injective J := by
    intro g u h
    funext i
    have h' : (i,g i) ∈ J u := h ▸ mem_image_of_mem _ (mem_univ i)
    simpa [J,eq_comm] using h'
  have hJ (g) : J g ∈ V := by
    obtain ⟨x,hx⟩ := hs (fun i => (g i).val)
    refine ⟨by rw [show J g = _ from rfl,card_image_of_injective _ ?_,card_univ]
               exact fun _ _ he => congrArg Prod.fst he, x, Set.mem_iInter₂.mpr ?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hx i
  have hv : m^k ≤ V.ncard := by
    have h' := Set.ncard_le_ncard (show Set.range J ⊆ V from Set.range_subset_iff.mpr hJ)
    simpa [Set.ncard_range_of_injective hj,Nat.card_eq_fintype_card,k] using h'
  have hcard : Fintype.card (ι × Fin m) = k * m := by simp [k]
  obtain ⟨x,hx⟩ := h.exists_mul_card_le_ncard (U := U) hu
    (hcard ▸ Nat.le_mul_of_pos_right k hm') (by
      rw [hcard]
      have hch : ((k*m).choose k : ℝ) ≤ (k*m : ℕ)^k := by
        exact_mod_cast Nat.choose_le_pow (k*m) k
      refine (mul_le_mul_of_nonneg_left hch (by positivity)).trans ?_
      push_cast
      rw [mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
      exact_mod_cast hv)
  have h' : {i | x ∈ U i}.ncard ≤ k := by
    have hle := Set.ncard_le_ncard_of_injOn (s := {i | x ∈ U i}) (t := Set.univ)
      (fun i => i.1) (fun _ _ => Set.mem_univ _) (by
        rintro ⟨i,j⟩ hj ⟨u,v⟩ hv (he : i = u)
        subst u
        have he : (j.val : ℝ) = v.val := Eq.trans (Eq.symm hj) hv
        exact Prod.ext rfl (Fin.ext (Nat.cast_injective (R := ℝ) he)))
    simpa [k,Nat.card_eq_fintype_card] using hle
  rw [hcard,Nat.cast_mul,mul_left_comm] at hx
  rw [div_lt_iff₀ hβ,mul_comm] at hm
  exact (lt_mul_of_one_lt_right (by positivity : (0 : ℝ) < k) hm).not_ge
    (hx.trans (Nat.cast_le.mpr h'))

/-- The mixed integer corollary of Theorem 1.3. The lower bound uses
all coordinate hyperplanes in a grid of growing side length. -/
theorem fractional_mixed (n d : ℕ) :
    fractionalHellyNumber (geom (mixed n d)).sets = (n+d+1 : ℕ) := by
  apply le_antisymm
  · have h := fractional (f := mixed n d) (by rw [helly_mixed]; exact ENat.natCast_ne_top _)
    rw [Module.finrank_prod] at h
    simpa [R] using h
  let l : Fin n ⊕ Fin d → (R n × R d) →ₗ[ℝ] ℝ
    | .inl i => (LinearMap.proj i).comp (LinearMap.fst ℝ _ _)
    | .inr j => (LinearMap.proj j).comp (LinearMap.snd ℝ _ _)
  rw [show n+d = Fintype.card (Fin n ⊕ Fin d) by simp]
  apply lower l
  intro g
  refine ⟨(fun i => g (.inl i),fun j => g (.inr j)),?_⟩
  rintro (i|j)
  · rfl
  · exact Int.cast_natCast _

end TopComb.MixedHelly
