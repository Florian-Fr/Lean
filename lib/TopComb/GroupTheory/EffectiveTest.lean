module

public import TopComb.GroupTheory.PlaneTest
public import TopComb.GroupTheory.DeflatedTest
public import TopComb.GroupTheory.DeflatedSmith
public import TopComb.GroupTheory.NormalPlaneOdd
public import TopComb.GroupTheory.CyclicTest

/-!
# Integral detection and positivity for p-groups

A test for an irreducible orbit is a pair of subgroups of relative index
p. The prescribed divisibility makes every coefficient integral. If the
table is monotone, all these differences, and hence the coefficients, are
nonnegative. The trivial orbit is detected by evaluation at the whole group.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory
open scoped Classical

universe u

variable {k : Type*} [Field k] [CharZero k] {G : Type u} [Group G] [Fintype G]

theorem table_trivial (V : FDRep k G) [Simple V] (hv : V.ρ.ker = ⊤) (H : Subgroup G) :
    table V H = 1 := by
  have hr := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  have : Nontrivial V := Representation.IsIrreducible.nontrivial hr
  obtain ⟨v, h⟩ := exists_ne (0 : V)
  let S : Subrepresentation (V.ρ : Representation k G V) :=
    ⟨Submodule.span k {v}, fun g w hw => by
      have hg : g ∈ V.ρ.ker := hv.symm ▸ mem_top _
      rw [MonoidHom.mem_ker.mp hg]
      exact hw⟩
  have hs : S ≠ ⊥ := by
    intro he
    have hm : v ∈ S.toSubmodule := Submodule.subset_span (Set.mem_singleton _)
    rw [he, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
    exact h hm
  have ht := (eq_bot_or_eq_top S).resolve_left hs
  have hd : Module.finrank k S.toSubmodule = 1 := finrank_span_singleton h
  rw [ht, Subrepresentation.toSubmodule_top, finrank_top] at hd
  rw [table_of_le_ker V (hv.symm ▸ le_top), hd, Nat.cast_one]

variable {p q : ℕ} [hp : Fact p.Prime]

theorem normal_of_relIndex (hG : IsPGroup p G) {H K : Subgroup G}
    (hi : H.relIndex K = p) : (H.subgroupOf K).Normal := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
  have hn' : n ≠ 0 := by
    intro he
    have h := H.relIndex_dvd_card K
    rw [hi, hn, he, pow_zero] at h
    exact hp.out.ne_one (Nat.eq_one_of_dvd_one h)
  exact normal_of_index_eq_minFac_card (hi.trans (by rw [hn, hp.out.pow_minFac hn']))

/-- On an odd p-group, a normal section of order p gives the required
divisibility for the real irreducible degree two. -/
theorem dividesDrop_odd (hG : IsPGroup p G) (hodd : p ≠ 2) {H K : Subgroup G}
    (hle : H ≤ K) (hi : H.relIndex K = p) : DividesDrop 1 2 H K := by
  intro f hf _
  have := normal_of_relIndex hG hi
  have he := hf.odd K (H.subgroupOf K) (show (H.relIndex K).Prime from hi.symm ▸ hp.out) (hi.trans_ne hodd)
  rw [map_subgroupOf_eq_of_le hle] at he
  simpa using he

/-- Once all faithful irreducibles of groups without a normal plane are
detected, all nontrivial irreducibles of p-groups have detecting pairs. -/
theorem testWith_induction (hG : IsPGroup p G)
    (P : ∀ (A : Type u) [Group A], ℕ → Subgroup A → Subgroup A → Prop)
    (res : ∀ (A : Type u) [Group A] (J : Subgroup A) (d : ℕ) (H K : Subgroup J),
      P J d H K → P A d (H.map J.subtype) (K.map J.subtype))
    (quo : ∀ (A : Type u) [Group A] (N : Subgroup A) [N.Normal] (d : ℕ)
      (H K : Subgroup (A ⧸ N)), P (A ⧸ N) d H K →
        P A d (H.comap (QuotientGroup.mk' N)) (K.comap (QuotientGroup.mk' N)))
    (base : ∀ (A : Type u) [Group A] [Fintype A] [Nontrivial A],
      IsPGroup p A → ¬ NormalPlane.HasNormalPlane p A → ∀ (U : FDRep k A) [Simple U],
      Function.Injective U.ρ → TestWith p U (P A))
    (V : FDRep k G) [Simple V] (hn : V.ρ.ker ≠ ⊤) : TestWith p V (P G) := by
  generalize he : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases h : Function.Injective V.ρ
    · have : Nontrivial G := by
        by_contra! h'
        exact hn (top_unique fun g _ => MonoidHom.mem_ker.mpr
          (by rw [Subsingleton.elim g 1, map_one]))
      by_cases hc : NormalPlane.HasNormalPlane p G
      · obtain ⟨N, hN, ⟨e⟩⟩ := hc
        have : Group.IsNilpotent G := hG.isNilpotent
        apply testWith_of_plane V h e
        intro J hj W _ hw
        have hj' : Nat.card J < n := by
          rw [← he, ← card_top (G := G)]
          exact card_lt_of_lt (lt_top_iff_ne_top.mpr hj)
        obtain ⟨d, H, K, hd, hdv, hh⟩ := ih _ hj' (hG.to_subgroup J) W hw rfl
        exact ⟨d, H, K, hd, res G J d H K hdv, hh⟩
      exact base G hG hc V h
    · apply testWith_of_quotient V hn
      intro W _ hw
      have hk := mt (V.ρ.ker_eq_bot_iff).mp h
      have hlt : Nat.card (G ⧸ V.ρ.ker) < n := by
        rw [← he, V.ρ.ker.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).mpr hk)
      obtain ⟨d, H, K, hd, hdv, hh⟩ := ih _ hlt (hG.to_quotient _) W hw rfl
      exact ⟨d, H, K, hd, quo G V.ρ.ker d H K hdv, hh⟩

theorem testWith_of_pgroup (hG : IsPGroup p G)
    (base : ∀ (A : Type u) [Group A] [Fintype A] [Nontrivial A],
      IsPGroup p A → ¬ NormalPlane.HasNormalPlane p A → ∀ (U : FDRep k A) [Simple U],
      Function.Injective U.ρ → TestWith p U (DividesDrop q))
    (V : FDRep k G) [Simple V] (hn : V.ρ.ker ≠ ⊤) : TestWith p V (DividesDrop q) := by
  refine testWith_induction hG (fun _ _ => DividesDrop q) ?_ ?_ base V hn
  · intro A _ J d H K hdv f hf hq
    exact hdv _ (isBorelSmith_map_subtype J hf) fun _ => hq _
  · intro A _ N _ d H K hdv f hf hq
    exact hdv _ (isBorelSmith_comap N hf) fun _ => hq _

/-- Integral realization from the detecting pairs. For q = 2, f is the real
dimension table and t the complex dimension table. -/
theorem dimensions_of_testWith (hG : IsPGroup p G) (hq : 0 < q)
    {f t : Subgroup G → ℤ} (hf : IsBorelSmith f) (he : f = (q : ℤ) • t)
    (hm : ∃ n : ℕ, 0 < n ∧ n • f ∈ dimensions k G)
    (ht : ∀ (V : FDRep k G) [Simple V], V.ρ.ker ≠ ⊤ → TestWith p V (DividesDrop q)) :
    t ∈ dimensions k G ∧ (IsMonotone f → t ∈ effectiveDimensions k G) := by
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have val (A : Subgroup G) : f A = q * t A := by rw [he, Pi.smul_apply, smul_eq_mul]
  apply dimensions_of_detection
  · obtain ⟨n, hn, hm⟩ := hm
    rw [he, natCast_zsmul, ← mul_smul] at hm
    exact ⟨n * q, mul_pos hn hq, hm⟩
  intro V _
  by_cases hv : V.ρ.ker = ⊤
  · refine ⟨LinearMap.proj ⊤, t ⊤, ?_, ?_, ?_, ?_⟩
    · exact (table_trivial V hv ⊤).trans_ne one_ne_zero
    · exact (congrArg (t ⊤ * ·) (table_trivial V hv ⊤)).trans (mul_one _) |>.symm
    · intro h
      exact (mul_nonneg_iff_of_pos_left hq').mp ((val ⊤) ▸ h.1 ⊤)
    · intro U _ hu
      apply table_zero_normal
      intro h
      apply hu
      funext H
      exact (table_trivial U (top_unique h) H).trans (table_trivial V hv H).symm
  obtain ⟨d, H, K, hd, hdiv, _, hle, hi, _, hD, hdet⟩ := ht V hv
  have hdt := hdiv f hf (fun A => ⟨_, val A⟩)
  rw [val H, val K, ← mul_sub, mul_dvd_mul_iff_left hq'.ne'] at hdt
  obtain ⟨c, hc⟩ := hdt
  refine ⟨LinearMap.proj (R := ℤ) (φ := fun _ => ℤ) H - LinearMap.proj K, c, ?_, ?_, ?_, ?_⟩
  · exact hD.trans_ne (by exact_mod_cast hd.ne')
  · change t H - t K = c * (table V H - table V K)
    rw [hc, hD, mul_comm]
  · intro h
    have := normal_of_relIndex hG hi
    have hl := h.2 K (H.subgroupOf K) p ((hG.to_subgroup K).to_quotient _)
    rw [map_subgroupOf_eq_of_le hle, val K, val H, mul_le_mul_iff_right₀ hq'] at hl
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hd : 0 < (d : ℤ))).mp
      (hc ▸ sub_nonneg.mpr hl)
  · intro U _ hu
    exact sub_eq_zero.mpr (by_contra (fun h => hu (hdet U h)))

end TopComb.BorelSmith
