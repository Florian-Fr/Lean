import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralLowHomology

/-!
# Commuting pairs in the second group homology

For commuting elements `u, v` of a group `G`, the chain `[u|v] - [v|u]` is a cycle of the
inhomogeneous complex, and its class `commClass` lies in `H₂(G; ℤ)`. It is natural in
homomorphisms (`map_commClass`), and it vanishes when `v = 1` (`commClass_one_right`).

A central extension `1 → K → E → G → 1` gives a 2-cocycle `f(g,h) = s(g)s(h)s(gh)⁻¹` with values
in the centre of `E`, for any set-theoretic section `s`. Evaluating `f` on cycles vanishes on
boundaries, and on `[u|v] - [v|u]` it gives the commutator of lifts of `u` and `v`. Hence the class
of a commuting pair is nonzero as soon as some lifts of `u` and `v` to a central extension do not
commute (`commClass_ne_zero`).

For the binary cover `Γ ⊂ Spin(d)` of the alternating group `A_{d+1}` with `d = 5, 6`, the triple
covers of `A₆` and `A₇` provide such an extension for lifts of any two disjoint three-cycles
(`exists_extension_of_disjoint`). So the class of such a pair in `H₂(Γ; ℤ)` is nonzero
(`commClass_spinSimplex_ne_zero`). This is the group-theoretic step of the proof of
Proposition `prop:Yhom` of the manuscript for `d = 5, 6`, where `H₂(Γ; ℤ) ≅ ℤ/3` comes from the
Schur multipliers of `A₆` and `A₇`.
-/

noncomputable section

open CategoryTheory CliffordAlgebra groupHomology Finsupp Equiv Equiv.Perm TopComb TopComb.StarCycle
  TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame

namespace SphericalRips.Torus

section Pairing

variable {G : Type} [Group G]

/-- The chain `[u|v] - [v|u]` of the inhomogeneous complex with trivial coefficients `ℤ`. -/
def commChain (u v : G) : G × G →₀ ℤ := single (u, v) 1 - single (v, u) 1

theorem d₂₁_single_trivial (g : G × G) (n : ℤ) :
    (d₂₁ (Rep.trivial ℤ G ℤ)).hom (single g n) =
      single g.2 n - single (g.1 * g.2) n + single g.1 n := by
  rw [d₂₁_single]
  rfl

theorem d₃₂_single_trivial (g : G × G × G) (n : ℤ) :
    (d₃₂ (Rep.trivial ℤ G ℤ)).hom (single g n) =
      single (g.2.1, g.2.2) n - single (g.1 * g.2.1, g.2.2) n + single (g.1, g.2.1 * g.2.2) n -
        single (g.1, g.2.1) n := by
  rw [d₃₂_single]
  rfl

/-- For commuting `u` and `v`, the chain `[u|v] - [v|u]` is a cycle. -/
theorem commChain_mem_cycles₂ {u v : G} (huv : u * v = v * u) :
    commChain u v ∈ cycles₂ (Rep.trivial ℤ G ℤ) := by
  change (d₂₁ (Rep.trivial ℤ G ℤ)).hom (commChain u v) = 0
  rw [commChain, map_sub, d₂₁_single_trivial, d₂₁_single_trivial]
  simp only
  rw [huv]
  abel

/-- The class in `H₂(G; ℤ)` of the cycle `[u|v] - [v|u]` of a commuting pair `u`, `v`. -/
def commClass {u v : G} (huv : u * v = v * u) : groupHomology (Rep.trivial ℤ G ℤ) 2 :=
  H2π (Rep.trivial ℤ G ℤ) ⟨commChain u v, commChain_mem_cycles₂ huv⟩

omit [Group G] in
/-- Evaluation of a function on `G × G` on chains. -/
def evalChain {M : Type} [AddCommGroup M] (f : G × G → M) : (G × G →₀ ℤ) →+ M :=
  liftAddHom fun g => zmultiplesHom M (f g)

omit [Group G] in
theorem evalChain_single {M : Type} [AddCommGroup M] (f : G × G → M) (g : G × G) (n : ℤ) :
    evalChain f (single g n) = n • f g := by
  rw [evalChain, liftAddHom_apply_single, zmultiplesHom_apply]

/-- **Evaluation of a 2-cocycle vanishes on boundaries.** -/
theorem evalChain_eq_zero_of_mem_boundaries₂ {M : Type} [AddCommGroup M] (f : G × G → M)
    (hf : ∀ a b c : G, f (b, c) - f (a * b, c) + f (a, b * c) - f (a, b) = 0)
    {x : G × G →₀ ℤ} (hx : x ∈ boundaries₂ (Rep.trivial ℤ G ℤ)) : evalChain f x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | single g n =>
    rw [d₃₂_single_trivial, map_sub, map_add, map_sub, evalChain_single, evalChain_single,
      evalChain_single, evalChain_single, ← zsmul_sub, ← zsmul_add, ← zsmul_sub, hf, zsmul_zero]

/-- The class of a commuting pair is natural in group homomorphisms. -/
theorem map_commClass {H : Type} [Group H] (φ : G →* H) {u v : G} (huv : u * v = v * u) :
    groupHomology.map φ (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ H ℤ)
        (𝟙 (Rep.trivial ℤ G ℤ)) 2 (commClass huv) =
      commClass (show φ u * φ v = φ v * φ u by rw [← map_mul, huv, map_mul]) := by
  have key := H2π_comp_map (k := ℤ) (A := Rep.trivial ℤ G ℤ) (B := Rep.trivial ℤ H ℤ) φ
    (𝟙 (Rep.trivial ℤ G ℤ))
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key)
    (⟨commChain u v, commChain_mem_cycles₂ huv⟩ : cycles₂ (Rep.trivial ℤ G ℤ))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [commClass, commClass, h]
  congr 1
  apply Subtype.ext
  change (chainsMap₂ (B := Rep.trivial ℤ H ℤ) φ (𝟙 (Rep.trivial ℤ G ℤ))).hom (commChain u v) =
    commChain (φ u) (φ v)
  ext p
  simp only [commChain, chainsMap₂, ModuleCat.hom_ofHom, LinearMap.coe_comp,
    Function.comp_apply, lmapDomain_apply, mapDomain_sub, mapDomain_single,
    mapRange.linearMap_apply, mapRange_apply, coe_sub, Pi.sub_apply]
  rfl

/-- The class of a pair with trivial second entry vanishes. -/
theorem commClass_one_right (u : G) : commClass (show u * 1 = 1 * u by group) = 0 := by
  rw [commClass, H2π_eq_zero_iff]
  have h := single_one_snd_sub_single_one_fst_mem_boundaries₂ (A := Rep.trivial ℤ G ℤ) u u 1
  exact h

end Pairing

section Extension

variable {E : Type} [Group E]

/-- The centre of a group is commutative. -/
@[reducible] def centerCommGroup : CommGroup (Subgroup.center E) :=
  { (inferInstance : Group (Subgroup.center E)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }

variable {G : Type} [Group G]

/-- **The class of a commuting pair is detected by a central extension.** If some lifts of
commuting elements `u`, `v` to a central extension of `G` do not commute, then the class of
`[u|v] - [v|u]` in `H₂(G; ℤ)` is nonzero. -/
theorem commClass_ne_zero {u v : G} (huv : u * v = v * u) (q : E →* G)
    (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center E) {a b : E} (ha : q a = u)
    (hb : q b = v) (hab : a * b ≠ b * a) : commClass huv ≠ 0 := by
  let : CommGroup (Subgroup.center E) := centerCommGroup
  intro h
  rw [commClass, H2π_eq_zero_iff] at h
  let s : G → E := Function.surjInv hq
  have hs : ∀ g, q (s g) = g := Function.surjInv_eq hq
  have hmem : ∀ g h : G, s g * s h * (s (g * h))⁻¹ ∈ Subgroup.center E := fun g h => hc (by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs, hs, mul_inv_cancel])
  let f : G × G → Additive (Subgroup.center E) := fun g =>
    Additive.ofMul ⟨s g.1 * s g.2 * (s (g.1 * g.2))⁻¹, hmem g.1 g.2⟩
  have hcomm : ∀ z ∈ Subgroup.center E, ∀ x : E, x * z = z * x := fun z hz x =>
    Subgroup.mem_center_iff.1 hz x
  have hf : ∀ a b c : G, f (b, c) - f (a * b, c) + f (a, b * c) - f (a, b) = 0 := by
    intro a b c
    have key : f (b, c) + f (a, b * c) = f (a * b, c) + f (a, b) := by
      apply Additive.toMul.injective
      apply Subtype.ext
      change (s b * s c * (s (b * c))⁻¹) * (s a * s (b * c) * (s (a * (b * c)))⁻¹) =
        (s (a * b) * s c * (s (a * b * c))⁻¹) * (s a * s b * (s (a * b))⁻¹)
      have e1 := hcomm _ (hmem b c) (s a)
      have e2 := hcomm _ (hmem a b) (s (a * b) * s c * (s (a * b * c))⁻¹)
      calc s b * s c * (s (b * c))⁻¹ * (s a * s (b * c) * (s (a * (b * c)))⁻¹)
          = (s b * s c * (s (b * c))⁻¹ * s a) * s (b * c) * (s (a * (b * c)))⁻¹ := by group
        _ = (s a * (s b * s c * (s (b * c))⁻¹)) * s (b * c) * (s (a * (b * c)))⁻¹ := by
          rw [e1]
        _ = s a * s b * (s (a * b))⁻¹ * (s (a * b) * s c * (s (a * b * c))⁻¹) := by
          rw [mul_assoc a b c]; group
        _ = _ := e2.symm
    rw [sub_add_eq_add_sub, sub_sub, key, sub_self]
  have h0 := evalChain_eq_zero_of_mem_boundaries₂ f hf h
  change evalChain f (commChain u v) = 0 at h0
  rw [commChain, map_sub, evalChain_single, evalChain_single, one_zsmul, one_zsmul,
    sub_eq_zero] at h0
  have h1 : s u * s v = s v * s u := by
    have h2 := congrArg (fun x => ((Additive.toMul x : Subgroup.center E) : E)) h0
    simp only [f, toMul_ofMul] at h2
    rw [huv] at h2
    exact mul_right_cancel h2
  have hk : ∀ x g, q x = g → ∃ k ∈ Subgroup.center E, x = k * s g := fun x g hx =>
    ⟨x * (s g)⁻¹, hc (by rw [MonoidHom.mem_ker, map_mul, map_inv, hx, hs, mul_inv_cancel]),
      by group⟩
  obtain ⟨k₁, hk₁, rfl⟩ := hk a u ha
  obtain ⟨k₂, hk₂, rfl⟩ := hk b v hb
  apply hab
  have c1 := hcomm _ hk₁ (s v)
  have c2 := hcomm _ hk₂ (s u)
  have c12 := hcomm _ hk₁ k₂
  calc k₁ * s u * (k₂ * s v) = k₁ * (s u * k₂) * s v := by group
    _ = k₁ * k₂ * (s u * s v) := by rw [c2]; group
    _ = k₂ * k₁ * (s v * s u) := by rw [h1, c12]
    _ = k₂ * (s v * k₁) * s u := by rw [c1]; group
    _ = k₂ * s v * (k₁ * s u) := by group

/-- The opposite of a central extension of `S` is a central extension of the opposite subgroup,
with lifts of the opposite elements. -/
theorem exists_extension_op {K : Type} [Group K] {S : Subgroup K} {u v : S}
    (h : ∃ (E : Type) (_ : Group E) (q : E →* S), Function.Surjective q ∧
      q.ker ≤ Subgroup.center E ∧ ∃ a b, q a = u ∧ q b = v ∧ a * b ≠ b * a) :
    ∃ (E : Type) (_ : Group E) (q : E →* S.op), Function.Surjective q ∧
      q.ker ≤ Subgroup.center E ∧ ∃ a b, q a = ⟨MulOpposite.op (u : K), Subgroup.mem_op.2 u.2⟩ ∧
        q b = ⟨MulOpposite.op (v : K), Subgroup.mem_op.2 v.2⟩ ∧ a * b ≠ b * a := by
  obtain ⟨E, _, q, hq, hc, a, b, ha, hb, hab⟩ := h
  let q' : Eᵐᵒᵖ →* S.op :=
    { toFun := fun e => ⟨MulOpposite.op (q e.unop : K), Subgroup.mem_op.2 (q e.unop).2⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        simp }
  refine ⟨Eᵐᵒᵖ, inferInstance, q', fun w => ?_, fun x hx => ?_, MulOpposite.op a,
    MulOpposite.op b, ?_, ?_, fun h => hab (MulOpposite.op_injective h).symm⟩
  · obtain ⟨e, he⟩ := hq ⟨(w : Kᵐᵒᵖ).unop, Subgroup.mem_op.1 w.2⟩
    refine ⟨MulOpposite.op e, Subtype.ext ?_⟩
    change MulOpposite.op (q e : K) = w
    rw [he]
    rfl
  · have hx' : x.unop ∈ q.ker := by
      have h1 := congrArg (fun w : S.op => ((w : Kᵐᵒᵖ).unop)) hx
      simp only [q', MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op] at h1
      exact Subtype.ext h1
    refine Subgroup.mem_center_iff.2 fun g => MulOpposite.unop_injective ?_
    simp only [MulOpposite.unop_mul]
    exact (Subgroup.mem_center_iff.1 (hc hx') g.unop).symm
  · exact Subtype.ext (by simp [q', ha])
  · exact Subtype.ext (by simp [q', hb])

end Extension

section Alternating

variable {α : Type} [DecidableEq α] [Fintype α]

/-- A binary cover stays a binary cover after relabelling the letters. -/
theorem isBinaryCover_conj {G : Type} [Group G] {π : G →* Perm α} {ζ : G}
    (hπ : IsBinaryCover π ζ) (ρ : Perm α) :
    IsBinaryCover ((MulAut.conj ρ).toMonoidHom.comp π) ζ where
  range_eq := by
    ext σ
    constructor
    · rintro ⟨g, rfl⟩
      have h : π g ∈ alternatingGroup α := hπ.range_eq ▸ ⟨g, rfl⟩
      rw [mem_alternatingGroup] at h ⊢
      simp [h]
    · intro hσ
      have h : ρ⁻¹ * σ * ρ ∈ π.range := by
        rw [hπ.range_eq, mem_alternatingGroup]
        rw [mem_alternatingGroup] at hσ
        simp [hσ]
      obtain ⟨g, hg⟩ := h
      refine ⟨g, ?_⟩
      simp [hg, mul_assoc]
  ker_eq g hg := hπ.ker_eq g (by
    simpa [mul_assoc, mul_inv_eq_one, mul_eq_one_iff_eq_inv] using hg)
  map_zeta := by simp [hπ.map_zeta]
  zeta_ne_one := hπ.zeta_ne_one
  zeta_sq := hπ.zeta_sq
  sq_eq := by
    intro a b c d hab hcd hac had hbc hbd g hg
    have inj : Function.Injective (ρ⁻¹ : Perm α) := (ρ⁻¹).injective
    refine hπ.sq_eq (inj.ne hab) (inj.ne hcd) (inj.ne hac) (inj.ne had) (inj.ne hbc)
      (inj.ne hbd) g ?_
    have h1 : π g = ρ⁻¹ * (swap a b * swap c d) * ρ := by
      rw [← hg]
      simp [mul_assoc]
    rw [h1, swap_apply_apply, swap_apply_apply]
    group

omit [Fintype α] in
/-- Six distinct letters can be moved to any six distinct letters. -/
theorem exists_perm_six {β : Type} [DecidableEq β] [Fintype β] (x : Fin 6 → β)
    (hx : Function.Injective x) (y : Fin 6 → β) (hy : Function.Injective y) :
    ∃ ρ : Perm β, ∀ i, ρ (x i) = y i := by
  let e : {b // b ∈ Set.range x} ≃ {b // b ∈ Set.range y} :=
    (Equiv.ofInjective x hx).symm.trans (Equiv.ofInjective y hy)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (x i) ⟨i, rfl⟩]
  change ((Equiv.ofInjective y hy) ((Equiv.ofInjective x hx).symm ⟨x i, ⟨i, rfl⟩⟩) : β) = y i
  rw [show (⟨x i, ⟨i, rfl⟩⟩ : Set.range x) = Equiv.ofInjective x hx i from rfl,
    Equiv.symm_apply_apply]
  rfl

omit [DecidableEq α] [Fintype α] in
/-- Six distinct letters give an injective family. -/
theorem injective_six {a b c d e f : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d)
    (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  have := hab.symm; have := hac.symm; have := had.symm; have := hae.symm; have := haf.symm
  have := hbc.symm; have := hbd.symm; have := hbe.symm; have := hbf.symm; have := hcd.symm
  have := hce.symm; have := hcf.symm; have := hde.symm; have := hdf.symm; have := hef.symm
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A three-cycle is `(a b c)` for three distinct letters. -/
theorem exists_eq_cycle {σ : Perm α} (hσ : σ.IsThreeCycle) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ σ = cycle a b c ∧ σ.support = {a, b, c} := by
  obtain ⟨a, ha⟩ : σ.support.Nonempty := by
    rw [← Finset.card_pos, hσ.card_support]
    decide
  have hnd := hσ.nodup_iff_mem_support.2 ha
  have heq := hσ.eq_swap_mul_swap_iff_mem_support.2 ha
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  exact ⟨a, σ a, σ (σ a), hnd.1.1, hnd.1.2, hnd.2, heq, hσ.support_eq_iff_mem_support.2 ha⟩

end Alternating

section Spin

/-- **Non-commuting lifts of disjoint three-cycles.** For the binary cover of the alternating
group on six or seven letters, lifts of two disjoint three-cycles have lifts to a central extension
by a group of order three that do not commute. -/
theorem exists_extension_of_disjoint {N : ℕ} (hN : 6 ≤ N) (hN' : N ≤ 7) {G : Type} [Group G]
    {π : G →* Perm (Fin N)} {ζ : G} (hπ : IsBinaryCover π ζ) {u v : G}
    (hu : (π u).IsThreeCycle) (hv : (π v).IsThreeCycle) (huv : (π u).Disjoint (π v)) :
    ∃ (E : Type) (_ : Group E) (q : E →* G), Function.Surjective q ∧
      q.ker ≤ Subgroup.center E ∧ ∃ a b, q a = u ∧ q b = v ∧ a * b ≠ b * a := by
  obtain ⟨a, b, c, hab, hac, hbc, hu', hsu⟩ := exists_eq_cycle hu
  obtain ⟨d, e, f, hde, hdf, hef, hv', hsv⟩ := exists_eq_cycle hv
  have hnot : ∀ x ∈ (π u).support, x ∉ (π v).support := fun x hx hx' =>
    (huv x).elim (Perm.mem_support.1 hx) (Perm.mem_support.1 hx')
  have hx : ∀ x ∈ ({a, b, c} : Finset (Fin N)), x ≠ d ∧ x ≠ e ∧ x ≠ f := by
    intro x hx
    rw [← hsu] at hx
    have h := hnot x hx
    rw [hsv] at h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h
  obtain ⟨had, hae, haf⟩ := hx a (by simp)
  obtain ⟨hbd, hbe, hbf⟩ := hx b (by simp)
  obtain ⟨hcd, hce, hcf⟩ := hx c (by simp)
  let x : Fin 6 → Fin N := ![a, b, c, d, e, f]
  let y : Fin 6 → Fin N := ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
    ⟨4, by omega⟩, ⟨5, by omega⟩]
  have hxi : Function.Injective x :=
    injective_six hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  have hyi : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [y, Fin.ext_iff]
  obtain ⟨ρ, hρ⟩ := exists_perm_six x hxi y hyi
  have hπ' := isBinaryCover_conj hπ ρ
  have hu'' : ((MulAut.conj ρ).toMonoidHom.comp π) u =
      cycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hu', conj_cycle]
    rw [show ρ a = ⟨0, by omega⟩ from hρ 0, show ρ b = ⟨1, by omega⟩ from hρ 1,
      show ρ c = ⟨2, by omega⟩ from hρ 2]
  have hv'' : ((MulAut.conj ρ).toMonoidHom.comp π) v =
      cycle ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩ := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hv', conj_cycle]
    rw [show ρ d = ⟨3, by omega⟩ from hρ 3, show ρ e = ⟨4, by omega⟩ from hρ 4,
      show ρ f = ⟨5, by omega⟩ from hρ 5]
  obtain ⟨E, _, q, hq, hc, -, a', b', ha', hb', hab'⟩ :=
    TripleCover.exists_extension hN hN' hπ' hu'' hv''
  exact ⟨E, inferInstance, q, hq, hc, a', b', ha', hb', hab'⟩

/-- **The class of a pair of lifts of disjoint three-cycles is nonzero** in the second integral
homology of the opposite binary simplex group, for `d = n + 1 ∈ {5, 6}`. This group is the deck
group of the Spin cover of `Q_d = SO(d)/A_{d+1}`. -/
theorem commClass_spinSimplex_ne_zero {n : ℕ} [NeZero (n + 1)] (hn : n = 4 ∨ n = 5)
    {u v : SpinSimplexGroup n}
    (hu : (spinSimplexPerm n u).IsThreeCycle) (hv : (spinSimplexPerm n v).IsThreeCycle)
    (huv : (spinSimplexPerm n u).Disjoint (spinSimplexPerm n v))
    (hc : (⟨MulOpposite.op (u : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 u.2⟩ :
        (SpinSimplexGroup n).op) * ⟨MulOpposite.op (v : realCliffordSpinGroupZero (n + 1)),
          Subgroup.mem_op.2 v.2⟩ =
      ⟨MulOpposite.op (v : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 v.2⟩ *
        ⟨MulOpposite.op (u : realCliffordSpinGroupZero (n + 1)), Subgroup.mem_op.2 u.2⟩) :
    commClass hc ≠ 0 := by
  have : Nontrivial (Fin (n + 1) → ℝ) := inferInstance
  have hπ := isBinaryCover_spinSimplex n (by omega)
  have h := exists_extension_of_disjoint (N := n + 2) (by omega) (by omega) hπ hu hv huv
  obtain ⟨E, _, q, hq, hcen, a, b, ha, hb, hab⟩ := exists_extension_op h
  exact commClass_ne_zero hc q hq hcen ha hb hab

end Spin

end SphericalRips.Torus
