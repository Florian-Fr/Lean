module

public import TopComb.EulerCharacteristic.RetractGroup
public import TopComb.EulerCharacteristic.TorusAction
public import TopComb.Cech.TorusDimensionConnected
public import TopComb.TransformationGroups.StrataHomogeneous

@[expose] public section

/-!
# Free torus actions through equivariant maps

Let `G` be a compact Lie group. A strictly increasing chain of closed subgroups of `G` in which
each subgroup has infinite index in the next one has bounded length (`exists_chain_bound`).
Consequently, if a torus of large rank acts freely by `G`-maps on a compact `G`-space `Z`, it has no
fixed points on `Z^K/NK`, and `χ(Z^K/NK) = 0` (`exists_forall_fixedOrbitEulerChar_eq_zero`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

section Chain

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Chains of closed subgroups**: in a compact Lie group `G` there is a bound for the length of
chains `S₀ ≤ S₁ ≤ ⋯ ≤ S_k` of closed subgroups such that every quotient `S_{i+1}/S_i` is
infinite. -/
theorem exists_chain_bound (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ N : ℕ, ∀ (k : ℕ) (S : ℕ → Subgroup G), (∀ i, IsClosed (S i : Set G)) →
      (∀ i < k, S i ≤ S (i + 1)) → (∀ i < k, Infinite (S (i + 1) ⧸ (S i).subgroupOf (S (i + 1)))) →
        k ≤ N := by
  have := hG.t2Space
  have hbot : IsClosed ((⊥ : Subgroup G) : Set G) := by simp
  obtain ⟨N, hN, -⟩ := exists_coveringDim_quotient_eq hG hbot
  refine ⟨N, fun k S hS hmono hinf => ?_⟩
  choose b hb _ using fun i => exists_coveringDim_quotient_eq hG (hS i)
  have hstep : ∀ i < k, b (i + 1) + 1 ≤ b i := fun i hi => by
    have h := (finite_quotient_iff_coveringDim_eq hG (hS i) (hS (i + 1)) (hmono i hi)).2
      (not_finite_iff_infinite.2 (hinf i hi))
    rw [hb, hb] at h
    exact_mod_cast h
  have hsum : ∀ i ≤ k, b i + i ≤ b 0 := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      have h₁ := ih (by omega)
      have h₂ := hstep i (by omega)
      omega
  have h₀ := coveringDim_quotient_eq_add hG hbot (hS 0) bot_le
  obtain ⟨b', c', hb', hc', hbc', -⟩ := exists_coveringDim_quotient_eq_add hG hbot (hS 0) bot_le
  have h₁ : N = b' + c' := by
    rw [hN] at hbc'
    exact_mod_cast hbc'
  have h₂ : b 0 = b' := by
    have h := (hb 0).symm.trans hb'
    exact_mod_cast h
  have := hsum k le_rfl
  omega

/-- Finite powers of a compact Lie group are compact Lie groups. -/
theorem isFiniteDimRealLieGroup_pi (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (k : ℕ) :
    TopologicalGroup.IsFiniteDimRealLieGroup (Fin k → G) := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  apply isFiniteDimRealLieGroup_iff_exists_orthogonal.mpr
  apply hasNoSmallSubgroups_iff_exists_orthogonal.mp
  obtain ⟨U, hU, hu⟩ := hG.hasNoSmallSubgroups
  refine ⟨⋂ i : Fin k, (fun t : Fin k → G => t i) ⁻¹' U,
    Filter.iInter_mem.mpr fun i => (continuous_apply i).continuousAt hU, ?_⟩
  intro A hA
  refine eq_bot_iff.mpr fun t ht => Subgroup.mem_bot.mpr (funext fun i => ?_)
  let e := Pi.evalMonoidHom (fun _ : Fin k => G) i
  have he : A.map e = ⊥ := hu _ (by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_iInter.mp (hA hx) i)
  have ht' : e t ∈ A.map e := ⟨t, ht, rfl⟩
  rw [he] at ht'
  exact Subgroup.mem_bot.mp ht'

end Chain

section FreeTorus

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Free torus actions through `G`-maps** (cf. tom Dieck IV(1.14)): for a compact Lie group `G`
there is a number `N` with the following property. If the group `G × Tᵏ` with `k > N` acts on the
compact space `Z` in such a way that `Z` is a `(G × Tᵏ)`-ENR and the torus `Tᵏ` acts freely, then
`χ(Z^K/NK) = 0` for all closed subgroups `K` of `G`. -/
theorem exists_forall_fixedOrbitEulerChar_eq_zero
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ N : ℕ, ∀ k, N < k → ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [MulAction G Z]
      [MulAction (G × (Fin k → Circle)) Z],
      (∀ (g : G) (z : Z), ((g, 1) : G × (Fin k → Circle)) • z = g • z) →
      IsGENR (G × (Fin k → Circle)) Z →
      (∀ (t : Fin k → Circle) (z : Z), ((1, t) : G × (Fin k → Circle)) • z = z → t = 1) →
      ∀ K : Subgroup G, IsClosed (K : Set G) → fixedOrbitEulerChar K Z = 0 := by
  obtain ⟨N, hN⟩ := exists_chain_bound hG
  refine ⟨N, fun k hk Z _ _ _ _ hcomp h hfree K hK => ?_⟩
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have hGZ : IsGENR G Z := h.of_monoidHom (MonoidHom.inl G (Fin k → Circle))
    (continuous_id.prodMk continuous_const) hcomp
  have := h.continuousSMul
  have := hGZ.continuousSMul
  have := h.isENR.metrizableSpace
  obtain ⟨hQ, hQc⟩ := hGZ.isENR_fixedOrbitSpace hG hK
  have := hQ.metrizableSpace
  have hcomm : ∀ (g : G) (t : Fin k → Circle) (z : Z),
      ((1, t) : G × (Fin k → Circle)) • g • z = g • ((1, t) : G × (Fin k → Circle)) • z := by
    intro g t z
    rw [← hcomp, ← hcomp, smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk]
    simp only [one_mul, mul_one]
  have hsplit : ∀ (g : G) (t : Fin k → Circle) (z : Z),
      ((g, t) : G × (Fin k → Circle)) • z = g • ((1, t) : G × (Fin k → Circle)) • z := by
    intro g t z
    rw [← hcomp, smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  let _ : MulAction (Fin k → Circle) (FixedOrbitSpace K Z) :=
    { smul := fun t => Quotient.map (fun z : fixedSubMulAction K Z =>
        ⟨((1, t) : G × (Fin k → Circle)) • (z : Z), fun g hg => by
          rw [← hcomm, z.2 g hg]⟩) (by
            rintro _ z ⟨n, rfl⟩
            exact ⟨n, Subtype.ext (hcomm n t z).symm⟩)
      one_smul := fun q => by
        induction q using Quotient.inductionOn with | h z => ?_
        exact congrArg (Quotient.mk _) (Subtype.ext (one_smul (G × (Fin k → Circle)) (z : Z)))
      mul_smul := fun s t q => by
        induction q using Quotient.inductionOn with | h z => ?_
        refine congrArg (Quotient.mk _) (Subtype.ext ?_)
        change ((1, s * t) : G × (Fin k → Circle)) • (z : Z) =
          ((1, s) : G × (Fin k → Circle)) • ((1, t) : G × (Fin k → Circle)) • (z : Z)
        rw [smul_smul, Prod.mk_mul_mk, one_mul] }
  have hmk : ∀ (t : Fin k → Circle) (z : fixedSubMulAction K Z),
      t • (Quotient.mk _ z : FixedOrbitSpace K Z) = Quotient.mk _ z ↔
        ∃ n : Subgroup.normalizer (K : Set G),
          (n : G) • (z : Z) = ((1, t) : G × (Fin k → Circle)) • (z : Z) := by
    intro t z
    refine ⟨fun ht => ?_, fun ⟨n, hn⟩ => Quotient.sound ⟨n, Subtype.ext hn⟩⟩
    obtain ⟨n, hn⟩ := Quotient.exact ht
    exact ⟨n, congrArg Subtype.val hn⟩
  have : ContinuousSMul (Fin k → Circle) (FixedOrbitSpace K Z) := by
    have hq : IsOpenQuotientMap (Prod.map (id : (Fin k → Circle) → (Fin k → Circle))
        (Quotient.mk (orbitRel (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K Z)))) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_quotientMk
    refine ⟨hq.isQuotientMap.continuous_iff.2 (continuous_quotient_mk'.comp
      (Continuous.subtype_mk ?_ _))⟩
    exact (continuous_const.prodMk continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)
  -- finitely many isotropy groups
  have hfin : (range fun q : FixedOrbitSpace K Z => stabilizer (Fin k → Circle) q).Finite := by
    have hNc := Subgroup.isClosed_normalizer hK
    have hNL := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
    have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
      isCompact_iff_compactSpace.1 hNc.isCompact
    let ψ : Subgroup.normalizer (K : Set G) × (Fin k → Circle) →* G × (Fin k → Circle) :=
      (Subgroup.normalizer (K : Set G)).subtype.prodMap (MonoidHom.id _)
    let _ : MulAction (Subgroup.normalizer (K : Set G) × (Fin k → Circle)) Z :=
      MulAction.compHom Z ψ
    have h' : IsGENR (Subgroup.normalizer (K : Set G) × (Fin k → Circle)) Z :=
      h.of_monoidHom ψ (continuous_subtype_val.prodMap continuous_id) fun _ _ => rfl
    refine ((h'.finite_range_orbitTypeOf (isFiniteDimRealLieGroup_prod hNL
      (isFiniteDimRealLieGroup_pi TopologicalGroup.isFiniteDimRealLieGroup_circle k))).image
      fun o => (Quotient.out o : Subgroup _).map (MonoidHom.snd _ (Fin k → Circle))).subset ?_
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn with | h z => ?_
    refine ⟨orbitTypeOf _ (z : Z), mem_range_self _, ?_⟩
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (Quotient.out_eq (orbitTypeOf
      (Subgroup.normalizer (K : Set G) × (Fin k → Circle)) (z : Z)))
    have hsnd : (MonoidHom.snd (Subgroup.normalizer (K : Set G)) (Fin k → Circle)).comp
        (MulAut.conj a).toMonoidHom = MonoidHom.snd _ _ := by
      ext p i
      simp [mul_comm]
    change (Quotient.out _ : Subgroup _).map _ = _
    rw [← hsnd, ← Subgroup.map_map, ha]
    ext t
    refine Iff.trans ?_ (hmk t z).symm
    constructor
    · rintro ⟨⟨n, s⟩, hn, rfl⟩
      have hn : ((n : G), s) • (z : Z) = z := hn
      refine ⟨n⁻¹, ?_⟩
      change (n : G)⁻¹ • (z : Z) = ((1, s) : G × (Fin k → Circle)) • (z : Z)
      rw [inv_smul_eq_iff, ← hsplit, hn]
    · rintro ⟨n, hn⟩
      refine ⟨(n⁻¹, t), ?_, rfl⟩
      change ((n : G)⁻¹, t) • (z : Z) = z
      rw [hsplit, ← hn, inv_smul_smul]
  -- no fixed points
  have hno : IsEmpty (fixedPoints (Fin k → Circle) (FixedOrbitSpace K Z)) := by
    refine ⟨fun ⟨q, hq⟩ => ?_⟩
    induction q using Quotient.inductionOn with | h z => ?_
    let S : ℕ → Subgroup G := fun j =>
      { carrier := {g | g ∈ Subgroup.normalizer (K : Set G) ∧ ∃ t : Fin k → Circle,
          (∀ i : Fin k, j ≤ i → t i = 1) ∧
            g • (z : Z) = ((1, t) : G × (Fin k → Circle)) • (z : Z)}
        one_mem' := ⟨one_mem _, 1, fun _ _ => rfl, by rw [one_smul]; exact (one_smul _ _).symm⟩
        mul_mem' := by
          rintro g g' ⟨hg, t, ht, htz⟩ ⟨hg', t', ht', htz'⟩
          refine ⟨mul_mem hg hg', t' * t, fun i hi => by simp [ht i hi, ht' i hi], ?_⟩
          rw [mul_smul, htz', ← hcomm, htz, smul_smul, Prod.mk_mul_mk, one_mul]
        inv_mem' := by
          rintro g ⟨hg, t, ht, htz⟩
          refine ⟨inv_mem hg, t⁻¹, fun i hi => by simp [ht i hi], ?_⟩
          rw [inv_smul_eq_iff, ← hcomm, htz, smul_smul, Prod.mk_mul_mk, one_mul,
            inv_mul_cancel]
          exact (one_smul _ _).symm }
    have hSc : ∀ j, IsClosed (S j : Set G) := by
      intro j
      have hc : IsClosed {p : G × (Fin k → Circle) | p.1 ∈ Subgroup.normalizer (K : Set G) ∧
          (∀ i : Fin k, j ≤ i → p.2 i = 1) ∧
            p.1 • (z : Z) = ((1, p.2) : G × (Fin k → Circle)) • (z : Z)} := by
        have h₁ : IsClosed {p : G × (Fin k → Circle) | ∀ i : Fin k, j ≤ i → p.2 i = 1} := by
          simp only [ofPred_forall]
          exact isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
        have h₂ : Continuous fun p : G × (Fin k → Circle) => p.1 • (z : Z) :=
          continuous_fst.smul continuous_const
        have h₃ : Continuous fun p : G × (Fin k → Circle) =>
            ((1, p.2) : G × (Fin k → Circle)) • (z : Z) :=
          (continuous_const.prodMk continuous_snd).smul continuous_const
        exact ((Subgroup.isClosed_normalizer hK).preimage continuous_fst).inter
          (h₁.inter (isClosed_eq h₂ h₃))
      have himg : (S j : Set G) = Prod.fst '' {p : G × (Fin k → Circle) |
          p.1 ∈ Subgroup.normalizer (K : Set G) ∧ (∀ i : Fin k, j ≤ i → p.2 i = 1) ∧
            p.1 • (z : Z) = ((1, p.2) : G × (Fin k → Circle)) • (z : Z)} := by
        ext g
        exact ⟨fun ⟨hg, t, ht, htz⟩ => ⟨(g, t), ⟨hg, ht, htz⟩, rfl⟩,
          fun ⟨p, ⟨hg, ht, htz⟩, hp⟩ => hp ▸ ⟨hg, p.2, ht, htz⟩⟩
      rw [himg]
      exact (hc.isCompact.image continuous_fst).isClosed
    refine absurd (hN k S hSc (fun j _ g => ?_) fun j hj => ?_) (by omega)
    · rintro ⟨hg, t, ht, htz⟩
      exact ⟨hg, t, fun i hi => ht i (by omega), htz⟩
    · -- the circle in the coordinate `j` maps injectively to `S_{j+1}/S_j`
      have : Infinite Circle := by
        have := (Ioc_infinite (neg_lt_self Real.pi_pos)).to_subtype
        exact Infinite.of_injective _ Circle.argEquiv.symm.injective
      let τ : Circle → Fin k → Circle := fun c => Pi.mulSingle ⟨j, hj⟩ c
      choose n hn using fun c : Circle => (hmk (τ c) z).1 (hq _)
      have hmem : ∀ c, (n c : G) ∈ S (j + 1) := fun c =>
        ⟨(n c).2, τ c, fun i hi => by
          have hij : i ≠ ⟨j, hj⟩ := fun h => by
            rw [h] at hi
            simp at hi
          exact Pi.mulSingle_eq_of_ne (M := fun _ => Circle) hij c, hn c⟩
      refine Infinite.of_injective (fun c : Circle =>
        ((⟨n c, hmem c⟩ : S (j + 1)) : S (j + 1) ⧸ (S j).subgroupOf (S (j + 1))))
        fun c c' hcc' => ?_
      have hcc'' : ((⟨n c, hmem c⟩ : S (j + 1)) : S (j + 1) ⧸ (S j).subgroupOf (S (j + 1))) =
        ((⟨n c', hmem c'⟩ : S (j + 1)) : S (j + 1) ⧸ (S j).subgroupOf (S (j + 1))) := hcc'
      have hm := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hcc'')
      obtain ⟨-, t, ht, htz⟩ : (n c : G)⁻¹ * n c' ∈ S j := hm
      rw [mul_smul, inv_smul_eq_iff, ← hcomm, hn, hn, smul_smul, Prod.mk_mul_mk, one_mul] at htz
      have h1 : t * τ c * (τ c')⁻¹ = 1 := by
        refine hfree _ (((1, τ c') : G × (Fin k → Circle)) • (z : Z)) ?_
        rw [smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel_right, ← htz]
      have h2 := congrFun h1 ⟨j, hj⟩
      simp only [τ, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.one_apply,
        ht ⟨j, hj⟩ le_rfl, one_mul] at h2
      exact mul_inv_eq_one.1 h2
  have key := (eulerChar_fixedPoints_torus hfin (A := ∅) isClosed_empty (fun g => by simp)
    hQ.cohomologyFG).2
  rw [eulerChar_of_isEmpty] at key
  exact key.symm

end FreeTorus

end TopComb
