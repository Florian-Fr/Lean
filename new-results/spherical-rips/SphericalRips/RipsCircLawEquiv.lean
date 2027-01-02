import SphericalRips.RipsCircLawPad

/-!
# Rotation equivariance of the circle attachments

The rotations act on all pieces of the attachment of Proposition `prop:circle`(1): `SO(m)` acts
on the split-weight bundle `D_N = SO(m) ×_{G⁺} F_N` and on the disk bundle
`D = SO(m) ×_{G⁺} P` by left multiplication, the law maps, the merging and unsplitting maps and
the boundary law map are equivariant, and for the circle (`m = 2`) the stabilizer `K` of the
pole of `S²` acts on the attachment `C^{(p)}_N(u_p) ∪_f D°_p`, with `circAttMap` equivariant.
These are the actions from which the bundles `SO(3) ×_{SO(2)} (−)` of Section `sec:marked` are
formed.

* `dRot`, `lawD_dRot`, `merge_dRot`, `unsplit_attLeft`, `lawC_dRot`: the left action on `D_N`;
* `attLeft`, `attGauge_attLeft`: the left action on `D = G ×_H P`, preserving the boundary;
* `attSpMap`: maps of attachments induced by compatible maps of the pieces;
* the action of `K` on `AttSp (SStar _) (circAttF _ _ _)` and `circAttMap_kSmul`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace

namespace SphericalRips.CircLaw

open SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom

/-! ## The left action on the associated disk bundles -/

section AttLeft

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (H : Subgroup G) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)

/-- The left translation on the total space `G × P`. -/
def attTotLeft (g : G) (p : AttTot H ρ hρ) : AttTot H ρ hρ :=
  (((g * (p : G × Disk μ).1), (p : G × Disk μ).2) : G × Disk μ)

theorem attTotLeft_smul (g : G) (h : H) (p : AttTot H ρ hρ) :
    attTotLeft H ρ hρ g (h • p) = h • attTotLeft H ρ hρ g p := by
  change ((g * ((p : G × Disk μ).1 * ((h : G))⁻¹), linMap (ρ h) (hρ h) (p : G × Disk μ).2) :
      G × Disk μ) = ((g * (p : G × Disk μ).1) * ((h : G))⁻¹, linMap (ρ h) (hρ h) (p : G × Disk μ).2)
  rw [mul_assoc]

/-- **The left action of `G` on the disk bundle `G ×_H P`**, `g [a, v] = [g a, v]`. -/
def attLeft (g : G) : AttDisk H ρ hρ → AttDisk H ρ hρ :=
  Quotient.map' (attTotLeft H ρ hρ g) fun p q hpq => by
    obtain ⟨h, rfl⟩ := MulAction.orbitRel_apply.mp hpq
    exact MulAction.orbitRel_apply.mpr ⟨h, (attTotLeft_smul H ρ hρ g h q).symm⟩

theorem attLeft_attMk (g : G) (p : G × Disk μ) :
    attLeft H ρ hρ g (attMk H ρ hρ p) = attMk H ρ hρ ((g * p.1, p.2) : G × Disk μ) := rfl

theorem continuous_attLeft_apply :
    Continuous fun q : G × AttDisk H ρ hρ => attLeft H ρ hρ q.1 q.2 := by
  have hq := isQuotientMap_quotient_mk' (s := MulAction.orbitRel H (AttTot H ρ hρ))
  refine hq.continuous_lift_prod_right
    (g := fun q : G × AttDisk H ρ hρ => attLeft H ρ hρ q.1 q.2) ?_
  have h : Continuous fun q : G × (G × Disk μ) => ((q.1 * q.2.1, q.2.2) : G × Disk μ) :=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)
  exact continuous_quotient_mk'.comp h

theorem attTotLeft_one (p : AttTot H ρ hρ) : attTotLeft H ρ hρ 1 p = p := by
  change ((1 * (p : G × Disk μ).1, (p : G × Disk μ).2) : G × Disk μ) = (p : G × Disk μ)
  rw [one_mul]; rfl

theorem attTotLeft_mul (g g' : G) (p : AttTot H ρ hρ) :
    attTotLeft H ρ hρ (g * g') p = attTotLeft H ρ hρ g (attTotLeft H ρ hρ g' p) := by
  change ((g * g' * (p : G × Disk μ).1, (p : G × Disk μ).2) : G × Disk μ) =
    ((g * (g' * (p : G × Disk μ).1), (p : G × Disk μ).2) : G × Disk μ)
  rw [mul_assoc]

theorem attLeft_one (y : AttDisk H ρ hρ) : attLeft H ρ hρ 1 y = y := by
  induction y using Quotient.ind
  rename_i p
  exact congrArg (attMk H ρ hρ) (attTotLeft_one H ρ hρ p)

theorem attLeft_mul (g g' : G) (y : AttDisk H ρ hρ) :
    attLeft H ρ hρ (g * g') y = attLeft H ρ hρ g (attLeft H ρ hρ g' y) := by
  induction y using Quotient.ind
  rename_i p
  exact congrArg (attMk H ρ hρ) (attTotLeft_mul H ρ hρ g g' p)

/-- **The left action preserves the fibre gauge**, hence the boundary bundle. -/
theorem attGauge_attLeft (g : G) (y : AttDisk H ρ hρ) :
    attGauge H ρ hρ (attLeft H ρ hρ g y) = attGauge H ρ hρ y := by
  induction y using Quotient.ind
  rfl

theorem attLeft_mem_attSphere_iff (g : G) (y : AttDisk H ρ hρ) :
    attLeft H ρ hρ g y ∈ attSphere H ρ hρ ↔ y ∈ attSphere H ρ hρ := by
  change attGauge H ρ hρ (attLeft H ρ hρ g y) = 1 ↔ attGauge H ρ hρ y = 1
  rw [attGauge_attLeft]

end AttLeft

/-! ## The left action on the split-weight bundles -/

section DRot

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

omit [Fintype ι] [DecidableEq ι] in
theorem dKey_left (g : SOg m) {q q' : SOg m × Fib X N α} (h : dKey X q = dKey X q') :
    dKey X (g * q.1, q.2) = dKey X (g * q'.1, q'.2) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext ?_ ?_
  · change ((g * q.1 : SOg m) : SOg m ⧸ attGrp X) = ((g * q'.1 : SOg m) : SOg m ⧸ attGrp X)
    rw [QuotientGroup.eq] at h1 ⊢
    simpa [mul_assoc] using h1
  · change lawKey (fun i => rot m (g * q.1) (fx q.2 i), fp q.2) =
      lawKey (fun i => rot m (g * q'.1) (fx q'.2 i), fp q'.2)
    simp only [map_mul, orthEu_mul_apply]
    exact (lawKey_rot_eq_iff g).mpr h2

/-- **The left action of `SO(m)` on `D_N`**, `g [a, z] = [g a, z]`. -/
def dRot (g : SOg m) : C(DN X N α, DN X N α) :=
  dLift ⟨fun q => dMk (g * q.1, q.2),
    continuous_dMk.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)⟩
    fun _ _ h => dMk_eq_iff.mpr (dKey_left g h)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem dRot_dMk (g : SOg m) (q : SOg m × Fib X N α) :
    dRot g (dMk q) = dMk (g * q.1, q.2) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_dRot_apply : Continuous fun q : SOg m × DN X N α => dRot q.1 q.2 := by
  refine isQuotientMap_dMk.continuous_lift_prod_right
    (g := fun q : SOg m × DN X N α => dRot q.1 q.2) ?_
  exact continuous_dMk.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

omit [Fintype ι] [DecidableEq ι] in
theorem dRot_one (d : DN X N α) : dRot 1 d = d := by
  induction d using DN.ind with
  | h q => rw [dRot_dMk, one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem dRot_mul (g g' : SOg m) (d : DN X N α) : dRot (g * g') d = dRot g (dRot g' d) := by
  induction d using DN.ind with
  | h q => rw [dRot_dMk, dRot_dMk, dRot_dMk, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- **The law map is equivariant.** -/
theorem lawD_dRot (g : SOg m) (d : DN X N α) : lawD X N α (dRot g d) = rotB g (lawD X N α d) := by
  induction d using DN.ind with
  | h q =>
    rw [dRot_dMk, lawD_dMk, lawD_dMk, rotB_mk]
    refine congrArg BLaw.mk (Subtype.ext (Prod.ext (funext fun i => ?_) rfl))
    change rot m (g * q.1) (fx q.2 i) = rot m g (rot m q.1 (fx q.2 i))
    rw [map_mul]; rfl

variable (D : AttData m α X)

/-- **Merging is equivariant.** -/
theorem merge_dRot (g : SOg m) (d : DN X N α) :
    merge D (dRot g d) = attLeft _ _ _ g (merge D d) := by
  induction d using DN.ind with
  | h q => rfl

theorem dRot_mem_SN_iff (g : SOg m) (d : DN X N α) : dRot g d ∈ SN D N ↔ d ∈ SN D N := by
  change merge D (dRot g d) ∈ SStar D.inj ↔ merge D d ∈ SStar D.inj
  rw [merge_dRot]; exact attLeft_mem_attSphere_iff _ _ _ g _

/-- **Unsplitting is equivariant.** -/
theorem unsplit_attLeft (hN : Fintype.card ι ≤ N) (g : SOg m) (y : DStar D.inj) :
    unsplit hN D (attLeft _ _ _ g y) = dRot g (unsplit hN D y) := by
  induction y using Quotient.ind
  rfl

/-- **The boundary law map is equivariant.** -/
theorem lawC_dRot {C : Finset (Eu m) → Prop} [RotInv m C] (hα : BandParam m α)
    (hc : AttCond C X α) (hadm : CAdm m N α C) (g : SOg m) (a : SN D N) :
    lawC hα D hc hadm ⟨dRot g a.1, (dRot_mem_SN_iff D g a.1).2 a.2⟩ =
      rotB g (lawC hα D hc hadm a) := by
  apply forgetC_injective
  rw [forgetC_lawC, forgetC_rotB, forgetC_lawC]
  exact lawD_dRot g a.1

end DRot

/-! ## Maps of attachments -/

section AttSpMap

variable {D Q : Type} [TopologicalSpace D] [TopologicalSpace Q] (S : Set D) (f : C(S, Q))

/-- The map of attachments `Q ∪_f D → Q ∪_f D` induced by maps of `Q` and `D` compatible with
`S` and `f`. -/
def attSpMap (φQ : C(Q, Q)) (φD : C(D, D)) (hS : ∀ x, φD x ∈ S ↔ x ∈ S)
    (hf : ∀ s : S, f ⟨φD s, (hS s).2 s.2⟩ = φQ (f s)) : C(AttSp S f, AttSp S f) :=
  attDesc S f ((attDk S f).comp φD) ((attIn S f).comp φQ) fun s => by
    change attDk S f (φD s) = attIn S f (φQ (f s))
    rw [← hf s]
    exact attDk_comp_incl S f ⟨φD s, (hS s).2 s.2⟩

theorem attSpMap_attIn (φQ : C(Q, Q)) (φD : C(D, D)) (hS : ∀ x, φD x ∈ S ↔ x ∈ S)
    (hf : ∀ s : S, f ⟨φD s, (hS s).2 s.2⟩ = φQ (f s)) (q : Q) :
    attSpMap S f φQ φD hS hf (attIn S f q) = attIn S f (φQ q) := rfl

theorem attSpMap_attDk (φQ : C(Q, Q)) (φD : C(D, D)) (hS : ∀ x, φD x ∈ S ↔ x ∈ S)
    (hf : ∀ s : S, f ⟨φD s, (hS s).2 s.2⟩ = φQ (f s)) (x : D) :
    attSpMap S f φQ φD hS hf (attDk S f x) = attDk S f (φD x) := rfl

end AttSpMap

/-! ## The action of `K` on the circle attachment -/

section KAction

open SphericalRips.ModelHom (K)

variable {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) {N : ℕ} (hN : p ≤ N)

/-- The rotation of the disk bundle `D°_p` as a continuous map. -/
def dStarRot (g : SOg 2) : C(DStar (attData_polyM hp hp3).inj, DStar (attData_polyM hp hp3).inj) :=
  ⟨attLeft _ _ _ g, continuous_attLeft_apply (G := SOg 2) _ _ _ |>.comp
    (continuous_const.prodMk continuous_id)⟩

theorem dStarRot_mem_iff (g : SOg 2) (x : DStar (attData_polyM hp hp3).inj) :
    dStarRot hp hp3 g x ∈ SStar (attData_polyM hp hp3).inj ↔
      x ∈ SStar (attData_polyM hp hp3).inj :=
  attLeft_mem_attSphere_iff _ _ _ g x

/-- **The attaching map `f : S°_p → C^{(p)}_N(u_p)` is equivariant.** -/
theorem circAttF_rot (g : SOg 2) (s : SStar (attData_polyM hp hp3).inj) :
    circAttF hp hp3 hN ⟨dStarRot hp hp3 g s, (dStarRot_mem_iff hp hp3 g s).2 s.2⟩ =
      rotB g (circAttF hp hp3 hN s) := by
  have key : unsplitS (attData_polyM hp hp3) (card_zmod_le hN)
      ⟨dStarRot hp hp3 g s, (dStarRot_mem_iff hp hp3 g s).2 s.2⟩ =
      ⟨dRot g (unsplitS (attData_polyM hp hp3) (card_zmod_le hN) s).1,
        (dRot_mem_SN_iff _ g _).2 (unsplitS (attData_polyM hp hp3) (card_zmod_le hN) s).2⟩ :=
    Subtype.ext (unsplit_attLeft _ _ g s.1)
  have h := lawC_dRot (attData_polyM hp hp3) (bandParam_circ hp3) (attCond_polyM hp hp3)
    (cAdm_noPairCov (N := N) (bandParam_circ hp3) p) g
    (unsplitS (attData_polyM hp hp3) (card_zmod_le hN) s)
  rw [← key] at h
  exact h

/-- The rotation of the circle attachment by `g ∈ SO(2)`. -/
def attRot (g : SOg 2) :
    C(AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN),
      AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :=
  attSpMap _ _ (rotB g) (dStarRot hp hp3 g) (dStarRot_mem_iff hp hp3 g) (circAttF_rot hp hp3 hN g)

theorem attRot_attIn (g : SOg 2) (q : BLaw 2 N (-cos (uP p)) (NoPairCov p)) :
    attRot hp hp3 hN g (attIn _ _ q) = attIn _ _ (rotB g q) := rfl

theorem attRot_attDk (g : SOg 2) (x : DStar (attData_polyM hp hp3).inj) :
    attRot hp hp3 hN g (attDk _ _ x) = attDk _ _ (attLeft _ _ _ g x) := rfl

theorem attRot_one (y : AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :
    attRot hp hp3 hN 1 y = y := by
  rcases attSp_cases _ _ y with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · rw [attRot_attIn, rotB_one]
  · rw [attRot_attDk, attLeft_one]

theorem attRot_mul (g g' : SOg 2)
    (y : AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :
    attRot hp hp3 hN (g * g') y = attRot hp hp3 hN g (attRot hp hp3 hN g' y) := by
  rcases attSp_cases _ _ y with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · rw [attRot_attIn, attRot_attIn, attRot_attIn, rotB_mul]
  · rw [attRot_attDk, attRot_attDk, attRot_attDk, attLeft_mul]

/-- **The action of `K` on the circle attachment** `C^{(p)}_N(u_p) ∪_f D°_p`. -/
instance : MulAction K (AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) where
  smul k y := attRot hp hp3 hN (kRot k) y
  one_smul y := by
    change attRot hp hp3 hN (kRot 1) y = y
    rw [map_one, attRot_one]
  mul_smul k l y := by
    change attRot hp hp3 hN (kRot (k * l)) y =
      attRot hp hp3 hN (kRot k) (attRot hp hp3 hN (kRot l) y)
    rw [map_mul, attRot_mul]

theorem kSmul_att (k : K) (y : AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :
    k • y = attRot hp hp3 hN (kRot k) y := rfl

theorem continuous_attRot_apply : Continuous fun q : SOg 2 ×
    AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN) => attRot hp hp3 hN q.1 q.2 := by
  refine (isQuotientMap_attMk _ (circAttF hp hp3 hN)).continuous_lift_prod_right
    (g := fun q => attRot hp hp3 hN q.1 q.2) ?_
  have hsum : Continuous fun q : (SOg 2 × BLaw 2 N (-cos (uP p)) (NoPairCov p)) ⊕
      (SOg 2 × DStar (attData_polyM hp hp3).inj) =>
      Sum.elim (fun a => attIn _ (circAttF hp hp3 hN) (rotB a.1 a.2))
        (fun b => attDk _ (circAttF hp hp3 hN) (attLeft _ _ _ b.1 b.2)) q :=
    continuous_sum_dom.mpr ⟨(attIn _ _).continuous.comp continuous_rotB_apply,
      (attDk _ _).continuous.comp (continuous_attLeft_apply (G := SOg 2) _ _ _)⟩
  refine (hsum.comp (Homeomorph.prodSumDistrib).continuous).congr fun q => ?_
  rcases q with ⟨g, a | b⟩ <;> rfl

instance : ContinuousSMul K (AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) where
  continuous_smul := by
    have h : Continuous fun q : K × AttSp (SStar (attData_polyM hp hp3).inj)
        (circAttF hp hp3 hN) => attRot hp hp3 hN (kRot q.1) q.2 :=
      (continuous_attRot_apply hp hp3 hN).comp
        (f := fun q : K × AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN) =>
          (kRot q.1, q.2)) ((continuous_kRot.comp continuous_fst).prodMk continuous_snd)
    exact h

/-- **The map `C^{(p)}_N(u_p) ∪_f D°_p → C_N(u_p)` is `K`-equivariant.** -/
theorem circAttMap_kSmul (k : K)
    (y : AttSp (SStar (attData_polyM hp hp3).inj) (circAttF hp hp3 hN)) :
    circAttMap hp hp3 hN (k • y) = k • circAttMap hp hp3 hN y := by
  rw [kSmul_att, kSmul_def]
  rcases attSp_cases _ _ y with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · rw [attRot_attIn]
    change forgetC (rotB _ q) = rotB _ (forgetC q)
    exact forgetC_rotB _ q
  · rw [attRot_attDk]
    change lawD _ _ _ (unsplit _ _ (attLeft _ _ _ _ x)) = rotB _ (lawD _ _ _ (unsplit _ _ x))
    rw [unsplit_attLeft, lawD_dRot]

/-- The inclusion `C^{(p)}_N(u_p) → C^{(p)}_N(u_p) ∪_f D°_p` is `K`-equivariant. -/
theorem attIn_kSmul (k : K) (q : BLaw 2 N (-cos (uP p)) (NoPairCov p)) :
    attIn _ (circAttF hp hp3 hN) (k • q) = k • attIn _ (circAttF hp hp3 hN) q := rfl

end KAction

end SphericalRips.CircLaw
