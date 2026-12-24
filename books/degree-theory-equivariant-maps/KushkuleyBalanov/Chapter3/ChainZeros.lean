module

public import KushkuleyBalanov.Chapter3.ChainCylinder

/-!
# Chapter 3. Allowed zero types for a chain of stabilizers

At each zero the stabilizer fixes vector spaces of the same dimension
in the source and the target. The zero-set assertion also makes sense
for empty fixed spheres. In this case the corresponding cylinder data
are empty, and the extension needs no model along them.
-/

@[expose] public section

noncomputable section

open Module Metric Set MulAction Filter Topology Submodule
open scoped unitInterval RealInnerProductSpace

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (μ : G →* V ≃ₗᵢ[ℝ] V)

local notation "S" => sphere (0 : E) 1

/-- Only stabilizers with equal fixed ranks occur at zeros. -/
def EqualZeroRanks (F : C(S × I, V)) : Prop :=
  letI := orthogonalSphereMulAction ρ
  ∀ x t, F (x, t) = 0 →
    finrank ℝ (orthogonalFixed ρ (stabilizer G x)) =
      finrank ℝ (orthogonalFixed μ (stabilizer G x))

theorem orthogonalFixed_subgroup (K : Subgroup G) :
    orthogonalFixed ρ K = sphereFixedSpace (ρ.comp K.subtype) := by
  ext x
  exact ⟨fun h k => h k.val k.property, fun h g hg => h ⟨g, hg⟩⟩

theorem orthogonalFixed_top : orthogonalFixed ρ ⊤ = sphereFixedSpace ρ := by
  ext x
  exact ⟨fun h g => h g (Subgroup.mem_top _), fun h g _ => h g⟩

theorem orthogonalFixed_bot : orthogonalFixed ρ ⊥ = ⊤ := by
  apply top_unique
  intro x _ g hg
  change ρ g x = x
  rw [Subgroup.mem_bot.mp hg, map_one]
  rfl

private theorem rank_pos_of_sphere {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (x : sphere (0 : L) 1) : 0 < finrank ℝ L :=
  finrank_pos_iff.mpr ⟨⟨x.val, 0, ne_zero_of_mem_sphere one_ne_zero x⟩⟩

/-- A zero outside the assigned side forces equal dimensions. -/
theorem IsSemifreeCylinder.rank_eq_off {n : ℕ} [hd : Fact (finrank ℝ E = n + 1)]
    {φ ψ : C(S, V)} {f : C(sphere (0 : sphereFixedSpace ρ) 1 × I, sphereFixedSpace μ)}
    {F : C(S × I, V)} (h : IsSemifreeCylinder (n := n) ρ μ φ ψ f F)
    (hdim : finrank ℝ E ≤ finrank ℝ V)
    (x : S) (t : I) (hz : F (x, t) = 0) (hx : x.val ∉ sphereFixedSpace ρ) :
    finrank ℝ E = finrank ℝ V := by
  refine hdim.eq_or_lt.resolve_right fun hl => ?_
  have he : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 < finrank ℝ V := by
    rwa [finrank_euclideanSpace_fin, ← hd.out]
  exact hx ((mem_range_fixedSphereIncl ρ x).mp (h.regular.2.1 he (x, t) hz))

variable (H : Subgroup G)

local notation "R" => ρ.comp H.subtype
local notation "W" => μ.comp H.subtype
local notation "P" => sphereFixedSpace R
local notation "Q" => sphereFixedSpace W
local notation "B" => sphere (0 : P) 1

variable (hs : letI := orthogonalSphereMulAction ρ
               ∀ x : sphere (0 : E) 1,
                 stabilizer G x = ⊤ ∨ stabilizer G x = H ∨ stabilizer G x = ⊥)
  (hdim : finrank ℝ E ≤ finrank ℝ V)

include hs hdim in
/-- Pass the fixed-rank test from the middle cylinder to the ambient one. -/
theorem equalZeroRanks_of_middle {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    {φ ψ : C(S, V)} {F : C(S × I, V)} {f : C(B × I, Q)}
    (h : IsSemifreeCylinder (n := n) R W φ ψ f F)
    (ht : ∀ (x : B) t, f (x, t) = 0 → x.val.val ∈ sphereFixedSpace ρ →
      finrank ℝ (sphereFixedSpace ρ) = finrank ℝ (sphereFixedSpace μ))
    (hm : ∀ (x : B) t, f (x, t) = 0 → x.val.val ∉ sphereFixedSpace ρ →
      finrank ℝ P = finrank ℝ Q) :
    EqualZeroRanks ρ μ F := by
  let _ := orthogonalSphereMulAction ρ
  intro x t hz
  by_cases hx : x.val ∈ P
  · let y : B := ⟨⟨x.val, hx⟩, x.property⟩
    have hy := Submodule.coe_eq_zero.mp ((h.fixed y t).symm.trans hz)
    by_cases hg : x.val ∈ sphereFixedSpace ρ
    · have htop : stabilizer G x = ⊤ :=
        top_unique fun g _ => mem_stabilizer_iff.mpr (Subtype.ext (hg g))
      rw [htop, orthogonalFixed_top, orthogonalFixed_top]
      exact ht y t hy hg
    have hstab : stabilizer G x = H := by
      refine le_antisymm ?_ (fun g hg => mem_stabilizer_iff.mpr (Subtype.ext (hx ⟨g, hg⟩)))
      rcases hs x with e | e | e
      · exact (hg (fun g => congrArg Subtype.val (mem_stabilizer_iff.mp
          (show g ∈ stabilizer G x by rw [e]; exact Subgroup.mem_top _)))).elim
      · exact e.le
      · rw [e]; exact bot_le
    rw [hstab, orthogonalFixed_subgroup, orthogonalFixed_subgroup]
    exact hm y t hy hg
  have hb : stabilizer G x = ⊥ :=
    bot_unique fun g hg => Subgroup.mem_bot.mpr
      (free_off_subgroupFixed ρ H hs x hx g (congrArg Subtype.val (mem_stabilizer_iff.mp hg)))
  rw [hb, orthogonalFixed_bot, orthogonalFixed_bot, finrank_top, finrank_top]
  exact IsSemifreeCylinder.rank_eq_off R W h hdim x t hz hx

variable [Finite G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  (φ ψ : C(sphere (0 : E) 1, V)) (hφ : ∀ g x, φ (orthogonalSphereMap ρ g x) = μ g (φ x))
  (hψ : ∀ g x, ψ (orthogonalSphereMap ρ g x) = μ g (ψ x))
  (hbφ : ∀ x, ‖φ x‖ = 1) (hbψ : ∀ x, ‖ψ x‖ = 1)
  (hmid : finrank ℝ (sphereFixedSpace (ρ.comp H.subtype)) ≤
    finrank ℝ (sphereFixedSpace (μ.comp H.subtype)))
  (htop : finrank ℝ (sphereFixedSpace ρ) ≤ finrank ℝ (sphereFixedSpace μ))

local notation "U" => fixedQuotient ρ H
local notation "Y" => fixedQuotient μ H
local notation "A" => sphereFixedSpace U
local notation "C₀" => sphere (0 : A) 1
local notation "φH" => fixedEnd R W φ (fun h => hφ (Subtype.val h))
local notation "ψH" => fixedEnd R W ψ (fun h => hψ (Subtype.val h))

include hs hdim hφ hψ hbφ hbψ hmid htop

private theorem exists_chain_zeros [H.Normal] :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (F ⁻¹' {0}).Finite ∧ EqualZeroRanks ρ μ F := by
  rcases isEmpty_or_nonempty S with he | he
  · exact ⟨0, fun _ x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun p => isEmptyElim p.1, Set.finite_empty.subset (fun p _ => isEmptyElim p.1),
      fun x => isEmptyElim x⟩
  let n := finrank ℝ E - 1
  have hd : Fact (finrank ℝ E = n + 1) :=
    ⟨(Nat.sub_add_cancel (rank_pos_of_sphere he.some)).symm⟩
  have hf := free_off_subgroupFixed ρ H hs
  rcases isEmpty_or_nonempty B with hp | hp
  · let f : C(B × I, Q) := 0
    obtain ⟨F, hF, h⟩ := exists_subgroupCylinder_of_nonzero (n := n) ρ μ H hf hdim
      φ ψ hφ hψ hbφ hbψ f (fun p => isEmptyElim p.1) (fun _ x => isEmptyElim x)
      (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun h => isEmptyElim h.choose.1)
    exact ⟨F, hF, h.left, h.right, h.bound, IsSemifreeCylinder.finite R W φ ψ f h
      (Set.finite_empty.subset (fun p _ => isEmptyElim p.1)),
      equalZeroRanks_of_middle ρ μ H hs hdim h (fun x => isEmptyElim x)
        (fun x => isEmptyElim x)⟩
  let m := finrank ℝ P - 1
  have hP : Fact (finrank ℝ P = m + 1) :=
    ⟨(Nat.sub_add_cancel (rank_pos_of_sphere hp.some)).symm⟩
  rcases isEmpty_or_nonempty C₀ with ht | ht
  · let d : C(C₀ × I, sphereFixedSpace Y) := 0
    have hnone (p) (h : p.1 ∈ range (fixedSphereIncl U)) (he : (0 : C(B × I, Q)) p = 0) :
        ∀ᶠ q in 𝓝 p, (0 : C(B × I, Q)) q = 0 → q.1 ∈ range (fixedSphereIncl U) :=
      isEmptyElim h.choose
    obtain ⟨f, hm, -⟩ := exists_semifreeCylinder_of_model (n := m) U Y
      (fixedQuotient_semifree ρ H hs) hmid φH ψH (fixedEnd_quotient ρ μ H φ hφ)
      (fixedEnd_quotient ρ μ H ψ hψ) (fun x => hbφ (fixedSphereIncl R x))
      (fun x => hbψ (fixedSphereIncl R x)) d (fun x => isEmptyElim x)
      (fun x => isEmptyElim x) 0 (by simp) (by simp) (fun x => isEmptyElim x) hnone
    have hout (x : B) : x.val ∉ A := fun hx => isEmptyElim (⟨⟨x.val, hx⟩, x.property⟩ : C₀)
    have heq (x : B) (t : I) (hz : f (x, t) = 0) :=
      IsSemifreeCylinder.rank_eq_off U Y hm hmid x t hz (hout x)
    have hn (h : ∃ p, f p = 0) : finrank ℝ ↥Pᗮ ≤ finrank ℝ ↥Qᗮ := by
      have := heq _ _ h.choose_spec
      have := (P).finrank_add_finrank_orthogonal
      have := (Q).finrank_add_finrank_orthogonal
      omega
    obtain ⟨F, hF, h, -⟩ := lemma_3_8_subgroup (n := n) ρ μ H hf hdim
      φ ψ hφ hψ hbφ hbψ f hm.bound hm.equivariant
      (fun x => congrArg Subtype.val (hm.left x))
      (fun x => congrArg Subtype.val (hm.right x)) hn
    have hfin := IsSemifreeCylinder.finite U Y φH ψH d hm
      (Set.finite_empty.subset (fun p _ => isEmptyElim p.1))
    exact ⟨F, hF, h.left, h.right, h.bound, IsSemifreeCylinder.finite R W φ ψ f h hfin,
      equalZeroRanks_of_middle ρ μ H hs hdim h (fun x _ _ hx =>
        (hout x ((mem_fixedQuotient_iff ρ H x.val).mpr hx)).elim)
        (fun x t hz _ => heq x t hz)⟩
  let l := finrank ℝ A - 1
  have hA : Fact (finrank ℝ A = l + 1) :=
    ⟨(Nat.sub_add_cancel (rank_pos_of_sphere ht.some)).symm⟩
  obtain ⟨F, f, d, hb, h, hfin⟩ := lemma_3_8_three_stabilizers
    (n := n) (m := m) (l := l) ρ μ H hs hdim φ ψ hφ hψ hbφ hbψ hmid htop
  refine ⟨F, h.equivariant, h.outer.left, h.outer.right, h.outer.bound, hfin,
    equalZeroRanks_of_middle ρ μ H hs hdim h.outer ?_ ?_⟩
  · intro x t hz hx
    let y : C₀ := ⟨⟨x.val, (mem_fixedQuotient_iff ρ H _).mpr hx⟩, x.property⟩
    have hy := Submodule.coe_eq_zero.mp ((h.middle.fixed y t).symm.trans hz)
    refine htop.eq_or_lt.resolve_right fun hl => ?_
    have he' : finrank ℝ (EuclideanSpace ℝ (Fin l)) + 1 < finrank ℝ (sphereFixedSpace Y) := by
      rwa [finrank_euclideanSpace_fin, ← hA.out, fixedQuotient_finrank, fixedQuotient_finrank]
    exact h.regular.2.1 he' (y, t) hy
  · exact fun x t hz hx => IsSemifreeCylinder.rank_eq_off U Y h.middle hmid x t hz
      (mt (mem_fixedQuotient_iff ρ H x.val).mp hx)

/-- **Case of Lemma 3.8, finite zeros of permitted types for three stabilizers.**
The fixed sphere and the intermediate sphere may be empty. If H occurs
as a stabilizer, normality follows from the hypothesis on stabilizers. -/
theorem lemma_3_8_three_zeros :
    ∃ F : C(S × I, V), (∀ g x t, F (orthogonalSphereMap ρ g x, t) = μ g (F (x, t))) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (F ⁻¹' {0}).Finite ∧ EqualZeroRanks ρ μ F := by
  let _ := orthogonalSphereMulAction ρ
  by_cases h : ∃ x : S, stabilizer G x = H
  · have := normal_of_three_stabilizers ρ H hs h
    exact exists_chain_zeros ρ μ H hs hdim φ ψ hφ hψ hbφ hbψ hmid htop
  have h' (x : S) : stabilizer G x = ⊤ ∨ stabilizer G x = ⊤ ∨ stabilizer G x = ⊥ :=
    (hs x).imp_right fun ha => Or.inr (ha.resolve_left (fun he => h ⟨x, he⟩))
  apply exists_chain_zeros ρ μ ⊤ h' hdim φ ψ hφ hψ hbφ hbψ _ htop
  rwa [← orthogonalFixed_subgroup, ← orthogonalFixed_subgroup,
    orthogonalFixed_top, orthogonalFixed_top]

end KushkuleyBalanov
