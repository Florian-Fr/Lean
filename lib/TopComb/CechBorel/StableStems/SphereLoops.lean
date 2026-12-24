module

public import TopComb.CechBorel.StableStems.ConeSuspension
public import TopComb.CechBorel.StableStems.FunctionalSquares
public import TopComb.Homotopy.Backport.StableStem

/-!
# The squares on the mapping cone of an element of a homotopy group of a sphere

A generalized loop `p : (Iᴺ, ∂Iᴺ) → (Sⁿ, north pole)` is the same as a pointed map
`TauCeti.GenLoop.toSphere p : Sᴺ → Sⁿ`.

* `TopComb.Cech.isSuspension_sphere`: the suspension map `Sⁿ × [0, 1] → Sⁿ⁺¹` used for the
  suspension homomorphism of spheres is a suspension in the sense of `TopComb.Cech.IsSuspension`.
* `TopComb.Cech.sq_toSphere_suspension_ne_zero_iff`: `Sqᵏ` on the mapping cone of `p` and on the
  mapping cone of the suspension of `p`.
* `TopComb.Cech.coneSquare`: the function `π_N(Sⁿ) → ℤ₂`, `1 < n < N`, `k + n = N + 1`, with value
  `1` on `[p]` if and only if `Sqᵏ` is nonzero on `Ȟⁿ` of the mapping cone of `p`.
* `TopComb.Cech.coneSquare_sphereSuspensionHom`: it is invariant under the suspension homomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology TopComb.Smith Metric
open TauCeti
open scoped unitInterval Topology.Homotopy

namespace TopComb.Cech

open CechBorel

local notation "north" => TauCeti.sphereNorthPole

/-- The parametrization `d ↦ (d + 1) / 2` of `[0, 1]` by the segment `[-1, 1]`. -/
def segParam : C(SegDisk, I) where
  toFun d := ⟨((d : ℝ) + 1) / 2, by
    have := abs_le.1 (mem_closedBall_zero_iff.1 d.2)
    constructor <;> linarith [this.1, this.2]⟩
  continuous_toFun := by fun_prop

theorem segParam_injective : Function.Injective segParam := fun d d' h => by
  have h1 : ((d : ℝ) + 1) / 2 = ((d' : ℝ) + 1) / 2 := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

theorem segParam_surjective : Function.Surjective segParam := fun t =>
  ⟨⟨2 * t - 1, mem_closedBall_zero_iff.2 (abs_le.2
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)⟩, Subtype.ext (by
      change (2 * (t : ℝ) - 1 + 1) / 2 = t
      ring)⟩

theorem segParam_eq_iff (d : SegDisk) :
    segParam d = 0 ∨ segParam d = 1 ↔ d ∈ unitDiskBoundary ℝ := by
  change _ ↔ |(d : ℝ)| = 1
  rw [Subtype.ext_iff, Subtype.ext_iff, abs_eq zero_le_one]
  change ((d : ℝ) + 1) / 2 = 0 ∨ ((d : ℝ) + 1) / 2 = 1 ↔ _
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by rw [h]; norm_num)
    · exact Or.inl (by rw [h]; norm_num)

/-- The suspension map of `Sⁿ`, with the segment `[-1, 1]` as the first factor. -/
def segSphereSuspension (n : ℕ) [NeZero n] :
    C(SegDisk × UnitSphere (n + 1), UnitSphere (n + 1 + 1)) :=
  (sphereSuspensionMap n).comp ⟨fun p => (p.2, segParam p.1), by fun_prop⟩

theorem segSphereSuspension_apply (n : ℕ) [NeZero n] (d : SegDisk) (s : UnitSphere (n + 1)) :
    segSphereSuspension n (d, s) = sphereSuspensionMap n (s, segParam d) := rfl

/-- **The sphere `Sⁿ⁺¹` is the reduced suspension of `Sⁿ`**, `n ≥ 1`. -/
theorem isSuspension_sphere (n : ℕ) [NeZero n] :
    IsSuspension (north n) (north (n + 1)) (segSphereSuspension n) where
  surjective y := by
    obtain ⟨⟨s, t⟩, rfl⟩ := sphereSuspensionMap_surjective (n := n) y
    obtain ⟨d, rfl⟩ := segParam_surjective t
    exact ⟨(d, s), rfl⟩
  eq_base_iff d s := by
    rw [segSphereSuspension_apply, sphereSuspensionMap_eq_sphereNorthPole_iff, or_comm,
      ← segParam_eq_iff]
  injective {p q} h h0 := by
    obtain ⟨d, s⟩ := p
    obtain ⟨d', s'⟩ := q
    rw [segSphereSuspension_apply] at h h0
    rw [segSphereSuspension_apply, sphereSuspensionMap_eq_sphereSuspensionMap_iff] at h
    rcases h with h | h
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      rw [segParam_injective h2]
    · exact absurd (sphereSuspensionMap_eq_sphereNorthPole_iff.2 h.1) h0

/-- **The squares on the mapping cone of a suspended loop**: let `q` be the suspension
`(y, s) ↦ σ(p y, s)` of the generalized loop `p : (Iᵐ⁺¹, ∂) → (Sⁿ, north pole)`. Then `Sqᵏ` is
nonzero on `Ȟⁿ⁺¹` of the mapping cone of `q : Sᵐ⁺² → Sⁿ⁺¹` if and only if it is nonzero on `Ȟⁿ` of
the mapping cone of `p : Sᵐ⁺¹ → Sⁿ`. -/
theorem sq_toSphere_suspension_ne_zero_iff {m n k : ℕ} [NeZero n]
    (p : Ω^ (Fin (m + 1)) (UnitSphere (n + 1)) (north n))
    (q : Ω^ (Fin (m + 2)) (UnitSphere (n + 1 + 1)) (north (n + 1)))
    (hq : ∀ t, q t = sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1))))
    (h : k + n = m + 1 + 1) (h' : k + (n + 1) = m + 2 + 1) :
    sq (∅ : Set (MapCone (GenLoop.toSphere q))) k (n + 1) (m + 2 + 1) h' ≠ 0 ↔
      sq (∅ : Set (MapCone (GenLoop.toSphere p))) k n (m + 1 + 1) h ≠ 0 := by
  refine sq_mapCone_suspension_ne_zero_iff (a := segSphereSuspension (m + 1))
    (b := segSphereSuspension n) (fun d s => ?_) (isSuspension_sphere (m + 1))
    (t₀' := north (n + 1)) ?_ (NeZero.ne n) h h'
  · obtain ⟨y, rfl⟩ := cubeToSphere_surjective (m + 1) s
    rw [segSphereSuspension_apply, segSphereSuspension_apply, sphereSuspensionMap_cubeToSphere,
      GenLoop.toSphere_cubeToSphere, GenLoop.toSphere_cubeToSphere, hq, Fin.init_snoc,
      Fin.snoc_last]
  · rw [GenLoop.toSphere_sphereNorthPole]
    exact isSuspension_sphere n

section ConeSquare

variable {k n N : ℕ} [NeZero N] (hn : 2 ≤ n) (hN : n < N) (h : k + n = N + 1)

open scoped Classical in
/-- **The square on the mapping cone as a function on `π_N(Sⁿ)`**, `1 < n < N`, `k + n = N + 1`: the
class of `p` goes to `1 ∈ ℤ₂` if `Sqᵏ` is nonzero on `Ȟⁿ` of the mapping cone of `p`, and to `0`
otherwise. -/
def coneSquare : π_ N (UnitSphere (n + 1)) (north n) → ZMod 2 :=
  Quotient.lift (fun p => if sq (∅ : Set (MapCone (GenLoop.toSphere p))) k n (N + 1) h ≠ 0
    then 1 else 0) fun p q hpq => by
      have e := sq_mapCone_ne_zero_iff_of_homotopic hn hN h
        (GenLoop.homotopic_iff_toSphere.1 hpq).homotopic
      simp only [e]

theorem coneSquare_mk_eq_one_iff (p : Ω^ (Fin N) (UnitSphere (n + 1)) (north n)) :
    coneSquare hn hN h ⟦p⟧ = 1 ↔
      sq (∅ : Set (MapCone (GenLoop.toSphere p))) k n (N + 1) h ≠ 0 := by
  classical
  change (if _ then (1 : ZMod 2) else 0) = 1 ↔ _
  split_ifs with h0
  · exact iff_of_true rfl h0
  · exact iff_of_false zero_ne_one h0

end ConeSquare

theorem zmod_two_ext {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  revert a b
  decide

/-- **The square on the mapping cone is invariant under suspension.** -/
theorem coneSquare_sphereSuspensionHom {k n m : ℕ} [NeZero n] (hn : 2 ≤ n) (hN : n < m + 1)
    (h : k + n = m + 1 + 1) (hn' : 2 ≤ n + 1) (hN' : n + 1 < m + 2) (h' : k + (n + 1) = m + 2 + 1)
    (a : π_ (m + 1) (UnitSphere (n + 1)) (north n)) :
    coneSquare hn' hN' h' (sphereSuspensionHom n m a) = coneSquare hn hN h a := by
  induction a using Quotient.inductionOn with
  | h p =>
    let q : Ω^ (Fin (m + 2)) (UnitSphere (n + 1 + 1)) (north (n + 1)) :=
      ⟨⟨fun t => sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1))), by
        refine (sphereSuspensionMap n).continuous.comp (.prodMk (p.1.continuous.comp ?_)
          (continuous_apply _))
        exact continuous_pi fun i => continuous_apply _⟩, by
        rintro t ⟨i, hi⟩
        refine sphereSuspensionMap_eq_sphereNorthPole_iff.2 ?_
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl (p.2 _ ⟨i, hi⟩)⟩
    rw [sphereSuspensionHom_mk p q fun _ => rfl]
    refine zmod_two_ext ?_
    rw [coneSquare_mk_eq_one_iff]
    refine .trans ?_ (coneSquare_mk_eq_one_iff hn hN h p).symm
    exact sq_toSphere_suspension_ne_zero_iff p q (fun _ => rfl) h h'

end TopComb.Cech
