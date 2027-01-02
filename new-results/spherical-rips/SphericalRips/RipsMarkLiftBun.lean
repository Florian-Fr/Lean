import SphericalRips.RipsMarkLiftLaw
import SphericalRips.RipsModelHomA
import SphericalRips.RipsAttHomAttach

/-!
# Associated bundles of the marked lift and their attachments

Manuscript, Section `sec:marked`. For a space `T` with an action of the rotations `K ≅ SO(2)`
about the pole, `Bun T = SO(3) ×_K T` (`SphericalRips.ModelHom.Bun`).

* `t2Space_bun` and an instance: `SO(3) ×_K T` is Hausdorff (compact) when `T` is.
* `bunDesc`: maps out of `SO(3) ×_K T`, jointly continuous in a parameter, from `K`-balanced maps
  out of `SO(3) × T`.
* `bunLift`: **the associated marked lift** `SO(3) ×_K B'^C_N(θ) → B'^{C'}_{N+1}`,
  `[g, μ] ↦ g L_a(μ)`, jointly continuous in the lift parameter `a`.
* `isAttachment_bun`: **associated bundles carry attachments.** Let `ι : T' → T` be a
  `K`-equivariant injection and let `φ : P → T` be a map of a disk `P` which is equivariant for a
  finite group `H ⊆ K` acting linearly on `P`, such that `∂P` goes into `ι(T')`, the interior
  goes off `ι(T')` injectively modulo `H` (for the whole group `K`), and every point off `ι(T')`
  is a rotated image of `φ`. Then `SO(3) ×_K T` is obtained from the closed subset
  `SO(3) ×_K T'` by attaching the disk bundle `SO(3) ×_H P` along `SO(3) ×_H ∂P` through
  `[g, v] ↦ [g, φ v]` (`SphericalRips.AttHom.IsAttachment`). This is the passage from the circle
  attachments of Proposition `prop:circle`(1) to the attachments
  `M_p = M⁰_p ∪ SO(3) ×_{C_p} P°_p` in the proof of Theorem `thm:marked`.
-/

noncomputable section

open Topology Set

namespace SphericalRips.MarkLift

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.AttHom
open SphericalRips.ModelHom (K SO3 Bun BunTot)

variable {T : Type} [TopologicalSpace T] [MulAction K T] [ContinuousSMul K T]

/-! ## Point-set topology of `SO(3) ×_K T` -/

theorem continuous_smul_bunTot :
    Continuous fun q : K × BunTot T => q.1 • q.2 := by
  change Continuous fun q : K × BunTot T =>
    (((q.2 : SO3 × T).1 * ((q.1 : SO3))⁻¹, q.1 • (q.2 : SO3 × T).2) : SO3 × T)
  have h1 : Continuous fun q : K × BunTot T => (q.2 : SO3 × T) := continuous_snd
  have hk : Continuous fun q : K × BunTot T => ((q.1 : SO3)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_fst.comp h1).mul hk.inv).prodMk
    (continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp h1)))

theorem isOpenQuotientMap_q : IsOpenQuotientMap (Bun.q (T := T)) :=
  ⟨Bun.surjective_q, Bun.continuous_q, Bun.isOpenMap_q⟩

/-- `SO(3) ×_K T` is Hausdorff when `T` is (`K` is compact). -/
theorem t2Space_bun [T2Space T] : T2Space (Bun T) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_q]
  have hT : T2Space (BunTot T) := inferInstanceAs (T2Space (SO3 × T))
  have hset : {q : BunTot T × BunTot T | Bun.q q.1 = Bun.q q.2} =
      Prod.snd '' {r : K × (BunTot T × BunTot T) | r.1 • r.2.2 = r.2.1} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      exact ⟨k, x, y, hk, rfl, rfl⟩
    · rintro ⟨k, x', y', h, rfl, rfl⟩
      exact Quotient.sound ((MulAction.orbitRel_apply).2 ⟨k, h⟩)
  rw [hset]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_eq ?_ ?_)
  · exact continuous_smul_bunTot.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  · exact continuous_fst.comp continuous_snd

instance [T2Space T] : T2Space (Bun T) := t2Space_bun

instance [CompactSpace T] : CompactSpace (Bun T) :=
  have : CompactSpace (BunTot T) := inferInstanceAs (CompactSpace (SO3 × T))
  Quotient.compactSpace

/-! ## Maps out of `SO(3) ×_K T` -/

/-- Maps out of `P × SO(3) ×_K T` (`P` locally compact, a parameter space) from maps out of
`P × SO(3) × T` that are balanced for `K`: `F(a, g k, t) = F(a, g, k t)`. -/
def bunDesc {P Y : Type} [TopologicalSpace P] [LocallyCompactSpace P] [TopologicalSpace Y]
    (F : C(P × (SO3 × T), Y)) (hF : ∀ a g (k : K) t, F (a, (g * k, t)) = F (a, (g, k • t))) :
    C(P × Bun T, Y) where
  toFun q := Quotient.lift (fun b : BunTot T => F (q.1, (b : SO3 × T))) (by
      rintro ⟨g, t⟩ ⟨g', t'⟩ h
      obtain ⟨k, hk⟩ := (MulAction.orbitRel_apply).1 h
      rw [← hk]
      change F (q.1, (g' * ((k : SO3))⁻¹, k • t')) = F (q.1, (g', t'))
      rw [← hF, inv_mul_cancel_right]) q.2
  continuous_toFun := isOpenQuotientMap_q.isQuotientMap.continuous_lift_prod_right F.continuous

@[simp] theorem bunDesc_mk {P Y : Type} [TopologicalSpace P] [LocallyCompactSpace P]
    [TopologicalSpace Y] (F : C(P × (SO3 × T), Y))
    (hF : ∀ a g (k : K) t, F (a, (g * k, t)) = F (a, (g, k • t))) (a : P) (g : SO3) (t : T) :
    bunDesc F hF (a, Bun.mk g t) = F (a, (g, t)) := rfl

/-! ## The associated marked lift -/

section BunLift

/-- A rotation of `SO(3)`, as an element of `SOg 3`. -/
def soCast (g : SO3) : SOg 3 := g

theorem continuous_soCast : Continuous soCast := continuous_id

variable {N : ℕ} {α α' a₀ a₁ : ℝ} {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop}
  [RotInv 2 C] [RotInv 3 C'] (hD : LiftData N α α' a₀ a₁ C C')

/-- The rotation action on `B'^{C'}_{N+1}`, as a continuous map. -/
def rotBMap : C(SOg 3 × BLaw 3 (N + 1) α' C', BLaw 3 (N + 1) α' C') :=
  ⟨fun p => rotB p.1 p.2, continuous_rotB_apply⟩

/-- The map `(a, g, μ) ↦ (g, L_a(μ))`. -/
def bunLiftPair : C(Icc a₀ a₁ × (SO3 × BLaw 2 N α C), SOg 3 × BLaw 3 (N + 1) α' C') :=
  ⟨fun q => (soCast q.2.1, liftB hD (q.1, q.2.2)),
    (continuous_soCast.comp (continuous_fst.comp continuous_snd)).prodMk
      ((liftB hD).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- The map `(a, g, μ) ↦ g L_a(μ)`. -/
def bunLiftTot : C(Icc a₀ a₁ × (SO3 × BLaw 2 N α C), BLaw 3 (N + 1) α' C') :=
  rotBMap.comp (bunLiftPair hD)

/-- **The associated marked lift** `SO(3) ×_K B'^C_N → B'^{C'}_{N+1}`, `[g, μ] ↦ g L_a(μ)`,
jointly continuous in the lift parameter `a ∈ [a₀, a₁]`. -/
def bunLift : C(Icc a₀ a₁ × Bun (BLaw 2 N α C), BLaw 3 (N + 1) α' C') :=
  bunDesc (bunLiftTot hD) fun a g k t => by
    change rotB (soCast (g * (k : SO3))) (liftB hD (a, t)) = rotB (soCast g) (liftB hD (a, k • t))
    rw [liftB_kSmul, ← rotB_mul]
    rfl

@[simp] theorem bunLift_mk (a : Icc a₀ a₁) (g : SO3) (t : BLaw 2 N α C) :
    bunLift hD (a, Bun.mk g t) = rotB (soCast g) (liftB hD (a, t)) := rfl

end BunLift

/-! ## Attachments of associated bundles -/

section Attach

variable {T' : Type} [TopologicalSpace T'] [MulAction K T'] [ContinuousSMul K T']

theorem mk_mem_range_bunMap_iff (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t)
    (g : SO3) (t : T) : Bun.mk g t ∈ range (Bun.map ι hι) ↔ t ∈ range ι := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using Bun.ind with
    | h g' t' =>
      rw [Bun.map_mk, Bun.mk_eq_mk_iff] at hx
      obtain ⟨k, -, hk⟩ := hx
      exact ⟨k⁻¹ • t', by rw [hι, ← hk, inv_smul_smul]⟩
  · rintro ⟨t', rfl⟩
    exact ⟨Bun.mk g t', rfl⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : F → ℝ}
  (H : Subgroup SO3) (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v) (hHK : H ≤ K)

/-- An element of `H ⊆ K`, as a rotation about the pole. -/
def toKOf (h : H) : K := ⟨h, hHK h.2⟩

variable (φ : C(Disk μ, T)) (hφ : ∀ (h : H) v, φ (linMap (ρ h) (hρ h) v) = toKOf H hHK h • φ v)

/-- The map `SO(3) ×_H P → SO(3) ×_K T`, `[g, v] ↦ [g, φ v]`. -/
def attBun : C(AttDisk H ρ hρ, Bun T) where
  toFun := Quotient.lift (fun p : AttTot H ρ hρ =>
    Bun.mk (p : SO3 × Disk μ).1 (φ (p : SO3 × Disk μ).2)) (by
      rintro ⟨g, v⟩ ⟨g', v'⟩ hr
      obtain ⟨h, hh⟩ := (MulAction.orbitRel_apply).1 hr
      rw [← hh]
      change Bun.mk (g' * ((h : SO3))⁻¹) (φ (linMap (ρ h) (hρ h) v')) = Bun.mk g' (φ v')
      rw [hφ, ← Bun.mk_smul]
      change Bun.mk (g' * ((h : SO3))⁻¹ * (h : SO3)) (φ v') = Bun.mk g' (φ v')
      rw [inv_mul_cancel_right])
  continuous_toFun := continuous_quot_lift _ (Bun.continuous_mk.comp
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd) :
      Continuous fun p : SO3 × Disk μ => (p.1, φ p.2)))

theorem attBun_mk (g : SO3) (v : Disk μ) :
    attBun H ρ hρ hHK φ hφ (attMk H ρ hρ ((g, v) : SO3 × Disk μ)) = Bun.mk g (φ v) := rfl

theorem attGauge_mk' (g : SO3) (v : Disk μ) :
    attGauge H ρ hρ (attMk H ρ hρ ((g, v) : SO3 × Disk μ)) = μ v.1 := rfl

/-- **Associated bundles carry attachments** (the circle attachments of `prop:circle`(1) give the
attachments of `SO(3) ×_H P` to `SO(3) ×_K T'` inside `SO(3) ×_K T`). -/
theorem isAttachment_bun [CompactSpace T'] [T2Space T] [CompactSpace (AttDisk H ρ hρ)]
    (ι : C(T', T)) (hι : ∀ (k : K) t, ι (k • t) = k • ι t)
    (hS : ∀ v : Disk μ, μ v.1 = 1 → φ v ∈ range ι)
    (hN : ∀ v : Disk μ, μ v.1 ≠ 1 → φ v ∉ range ι)
    (hI : ∀ (v v' : Disk μ) (k : K), μ v.1 ≠ 1 → μ v'.1 ≠ 1 → k • φ v' = φ v →
      ∃ h : H, toKOf H hHK h = k ∧ v = linMap (ρ h) (hρ h) v')
    (hC : ∀ t, t ∉ range ι → ∃ (k : K) (v : Disk μ), t = k • φ v) :
    IsAttachment (attSphere H ρ hρ) (range (Bun.map ι hι)) (attBun H ρ hρ hHK φ hφ) := by
  have hQc : IsCompact (range (Bun.map ι hι)) := isCompact_range (Bun.map ι hι).continuous
  have hsurj : Function.Surjective (Sum.elim (Subtype.val : range (Bun.map ι hι) → Bun T)
      (attBun H ρ hρ hHK φ hφ)) := by
    intro y
    by_cases hy : y ∈ range (Bun.map ι hι)
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    · induction y using Bun.ind with
      | h g t =>
        have ht : t ∉ range ι := fun h => hy ((mk_mem_range_bunMap_iff ι hι g t).2 h)
        obtain ⟨k, v, rfl⟩ := hC t ht
        exact ⟨Sum.inr (attMk H ρ hρ ((g * (k : SO3), v) : SO3 × Disk μ)),
          by simp only [Sum.elim_inr, attBun_mk, Bun.mk_smul]⟩
  refine ⟨hQc.isClosed, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x hx
    induction x using Quotient.ind with
    | _ p =>
      obtain ⟨g, v⟩ := p
      exact (mk_mem_range_bunMap_iff ι hι g (φ v)).2 (hS v hx)
  · intro x hx
    induction x using Quotient.ind with
    | _ p =>
      obtain ⟨g, v⟩ := p
      exact fun h => hN v hx ((mk_mem_range_bunMap_iff ι hι g (φ v)).1 h)
  · intro x hx x' hx' hxx
    induction x using Quotient.ind with
    | _ p =>
    induction x' using Quotient.ind with
    | _ p' =>
      obtain ⟨g, v⟩ := p
      obtain ⟨g', v'⟩ := p'
      have h1 := Bun.mk_eq_mk_iff.1 hxx
      obtain ⟨k, hk1, hk2⟩ := h1
      obtain ⟨h, rfl, hv⟩ := hI v v' k hx hx' hk2
      refine Quotient.sound ((MulAction.orbitRel_apply).2 ⟨h, ?_⟩)
      change ((g' * ((h : SO3))⁻¹, linMap (ρ h) (hρ h) v') : SO3 × Disk μ) = (g, v)
      rw [← hv]
      exact Prod.ext hk1 rfl
  · intro y hy
    obtain ⟨z, hz⟩ := hsurj y
    cases z with
    | inl z => exact absurd (hz ▸ z.2) hy
    | inr z => exact ⟨z, hz⟩
  · have : CompactSpace (range (Bun.map ι hι)) := isCompact_iff_compactSpace.1 hQc
    have hc := Continuous.sumElim (f := (Subtype.val : range (Bun.map ι hι) → Bun T))
      continuous_subtype_val (attBun H ρ hρ hHK φ hφ).continuous
    exact IsClosedMap.isQuotientMap hc.isClosedMap hc hsurj

end Attach

end SphericalRips.MarkLift
