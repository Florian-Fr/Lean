import SphericalRips.RipsLawQuot

/-!
# Weight transport by the balancing tilt

Manuscript, proof of Proposition `prop:descent` (*Weights*), for the balanced law spaces: a
deformation of labeled tuples inside the band moves the weights of a point of `E_N` by the
balancing tilt. Along any connected family of tuples in the band the positive bases do not change
(`posBases_eq_of_isPreconnected`), so a positive dependence of the initial tuple stays tiltable,
and its balancing tilt is a positive dependence of the moved tuple with the same support.

* `tiltTransport γ`: for a continuous family `γ : T × E_N(α) → (S^n)^N` of tuples in the band at
  `-α'` satisfying `C`, with `T` preconnected and `γ(t₀, (x, p)) = x`, the continuous map
  `(t, (x, p)) ↦ (γ(t, (x, p)), balTilt(γ(t, (x, p)), p))` into `E_N(α')`;
* `transport_eq_zero_iff`, `transport_mapsTo_zeroStr`: it preserves every zero weight, hence the
  zero stratum and its complement;
* `transport_base`: at `t₀` it is the level inclusion (the tilt fixes balanced laws);
* `transport_smul`: it is `S_N`-equivariant when `γ` is.
-/

noncomputable section

open Finset Topology

namespace SphericalRips.Law

variable {m N : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop}
  {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

/-- The hypotheses on a family of tuples driving the weight transport. -/
structure TransportData (m N : ℕ) (α α' : ℝ) (C : Finset (Eu m) → Prop) (T : Type*)
    [TopologicalSpace T] where
  /-- The family of tuples. -/
  γ : C(T × BalLab m N α C, Fin N → Eu m)
  /-- The base time. -/
  t₀ : T
  base : ∀ z : BalLab m N α C, γ (t₀, z) = z.1.1
  band : ∀ q, γ q ∈ bandTup m (Fin N) α'
  cond : ∀ q, C (univ.image (γ q))

variable (D : TransportData m N α α' C T)

theorem TransportData.isTiltable (hα' : BandParam m α') (q : T × BalLab m N α C) :
    IsTiltable (D.γ q) q.2.1.2 := by
  have hc : Continuous fun t : T => D.γ (t, q.2) := D.γ.continuous.comp (by fun_prop)
  have h := isTiltable_of_isPreconnected hα' hc (fun t => D.band (t, q.2)) (s := D.t₀)
    (p := q.2.1.2) (by rw [D.base]; exact q.2.2.2.2) q.1
  exact h

/-- **The weight transport** `(t, (x, p)) ↦ (γ(t, x, p), balTilt(γ(t, x, p), p))`. -/
def tiltTransport (hα' : BandParam m α') : C(T × BalLab m N α C, BalLab m N α' C) :=
  ⟨fun q => ⟨(D.γ q, balTilt (D.γ q) q.2.1.2), D.band q, D.cond q,
    balTilt_isBal (D.isTiltable hα' q)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine D.γ.continuous.prodMk ?_
    have h := (continuousOn_balTilt (m := m) (ι := Fin N)).comp_continuous
      (f := fun q : T × BalLab m N α C => (D.γ q, q.2.1.2))
      (D.γ.continuous.prodMk (continuous_subtype_val.snd.comp continuous_snd))
      fun q => D.isTiltable hα' q
    exact h⟩

theorem transport_fst (hα' : BandParam m α') (q : T × BalLab m N α C) :
    (tiltTransport D hα' q).1.1 = D.γ q := rfl

theorem transport_snd (hα' : BandParam m α') (q : T × BalLab m N α C) :
    (tiltTransport D hα' q).1.2 = balTilt (D.γ q) q.2.1.2 := rfl

/-- The transport preserves every zero weight and every positive weight. -/
theorem transport_eq_zero_iff (hα' : BandParam m α') (q : T × BalLab m N α C) (i : Fin N) :
    (tiltTransport D hα' q).1.2 i = 0 ↔ q.2.1.2 i = 0 :=
  balTilt_eq_zero_iff (D.isTiltable hα' q) i

theorem transport_mem_zeroStr_iff (hα' : BandParam m α') (q : T × BalLab m N α C) :
    tiltTransport D hα' q ∈ zeroStr m N α' C ↔ q.2 ∈ zeroStr m N α C := by
  simp only [zeroStr, Set.mem_ofPred_eq]
  exact exists_congr fun i => transport_eq_zero_iff D hα' q i

/-- At the base time the transport is the level inclusion. -/
theorem transport_base (hα' : BandParam m α') (h : α ≤ α') (z : BalLab m N α C) :
    tiltTransport D hα' (D.t₀, z) = balLabMono h z := by
  apply Subtype.ext
  change ((D.γ (D.t₀, z), balTilt (D.γ (D.t₀, z)) z.1.2) :
    (Fin N → Eu m) × (Fin N → ℝ)) = z.1
  have hT := D.isTiltable hα' (D.t₀, z)
  rw [D.base] at hT ⊢
  rw [balTilt_eq_self hT z.2.2.2]

/-- **Equivariance of the transport**. -/
theorem transport_smul (hα' : BandParam m α')
    (hγ : ∀ (ρ : Equiv.Perm (Fin N)) t z, D.γ (t, ρ • z) = D.γ (t, z) ∘ ρ.symm)
    (ρ : Equiv.Perm (Fin N)) (t : T) (z : BalLab m N α C) :
    tiltTransport D hα' (t, ρ • z) = ρ • tiltTransport D hα' (t, z) := by
  apply Subtype.ext
  change ((D.γ (t, ρ • z), balTilt (D.γ (t, ρ • z)) (z.1.2 ∘ ρ.symm)) :
    (Fin N → Eu m) × (Fin N → ℝ)) =
      (D.γ (t, z) ∘ ρ.symm, balTilt (D.γ (t, z)) z.1.2 ∘ ρ.symm)
  rw [hγ, balTilt_comp_equiv]

end SphericalRips.Law
