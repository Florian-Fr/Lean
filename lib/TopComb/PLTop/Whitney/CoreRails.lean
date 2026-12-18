module

public import TopComb.PLTop.Whitney.RailPieces
public import TopComb.MW.GenPos.LinkPath

@[expose] public section

/-!
# The concrete rails of the core and their common breakpoints

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) is the rail surface
(`railW 3`, `PLTop/Whitney/RailTube.lean`) of four rails (`coreRail`):
* `A₀ = α`, the arc of `F`;
* `A₂ = β̃ + z₂ • ñ` and `A₃ = β̃ + (z₂ + 2μ) • ñ`, the slab rails: `β̃ t = β (s t)` is the path of
  the slab along `G`, `ñ t = Nf (s t) e₀` its first normal, and `z₂ = depth κ μ` the depth, equal
  to `κ - t` near `X`, to `-μ` in the middle and to `t - (1 - κ)` near `Y`;
* `A₁ = cRail`, the `c`-rail: near `X` (`t ≤ t₃`) the midpoint of `A₀` and `A₂` lifted towards
  the point `c'` with the weight `liftW t₂ t₃` (from `0` at `t₂` to `1` at `t₃`), in the middle
  the segment `c' + (t - t₃) e'`, near `Y` the mirror image ending at `c'' = c' + (1 - 2t₃) e'`.

The lift region `[t₂, t₃]` lies where the depth is `-μ` (`κ + μ ≤ t₂`), and the normal `ñ` is
constant near the ends (`[a, t₂]`, `[1 - t₂, b]`), where the depth varies. So every rail is affine
off the breakpoints of `α`, `β̃`, `ñ` and the corners `κ + μ`, `1 - (κ + μ)`, `t₂`, `t₃`,
`1 - t₃`, `1 - t₂` (`affOff_coreRail`), and `exists_core_pieces` gives one partition with a
positive gap, through these corners and any further given points, on whose pieces all four rails
are affine with slopes: the hypothesis of `injOn_railTube`.

* `affOff_of_pl`: a piecewise affine function on `[a, b]` is affine off finitely many points.
-/

noncomputable section

open Set

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A piecewise affine function on `[a, b]` is affine off finitely many points. -/
theorem affOff_of_pl {f : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hf : TauCeti.IsPiecewiseAffineOn f (Icc a b)) : ∃ B : Finset ℝ, AffOff f B a b := by
  classical
  obtain ⟨T, -, -, hTI, hT⟩ := MW.SectorPath.exists_breakpoints hab hf
    (fun _ : Unit => (univ : Set V)) (fun _ => convex_univ) (fun _ => isClosed_univ)
    (fun _ _ => mem_iUnion.2 ⟨(), trivial⟩)
  refine ⟨T, fun p q hp hpq hq hB => ?_⟩
  have hpI : p ∈ Icc a b := ⟨hp, hpq.le.trans hq⟩
  have hqI : q ∈ Icc a b := ⟨hp.trans hpq.le, hq⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hT (insert p (insert q T))
    (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    (by
      intro x hx
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | rfl | hx
      · exact hpI
      · exact hqI
      · exact hTI hx) p q
    ⟨by simp, by simp, hpq, fun r hr ⟨h1, h2⟩ => by
      simp only [Finset.mem_insert] at hr
      rcases hr with rfl | rfl | hr
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h2
      · rcases hB r hr with h | h <;> linarith⟩
  have key : ∀ y : ℝ, A y = A p + (y - p) • (A : ℝ →ᵃ[ℝ] V).linear 1 := by
    intro y
    have h := (A : ℝ →ᵃ[ℝ] V).linear_apply_vsub y p
    rw [vsub_eq_sub, vsub_eq_sub, show y - p = (y - p) • (1 : ℝ) by simp, map_smul] at h
    simp only [ContinuousAffineMap.coe_toAffineMap] at h
    rw [h]; abel
  exact ⟨_, fun x hx => by rw [hA hx, hA ⟨le_rfl, hpq.le⟩, key x]⟩

/-! ### The depth and the lift weight -/

/-- The depth of the slab rails: `κ - t` near `X`, `-μ` in the middle, `t - (1 - κ)` near `Y`. -/
def depth (κ μ t : ℝ) : ℝ :=
  if t ≤ κ + μ then κ - t else if t ≤ 1 - (κ + μ) then -μ else t - (1 - κ)

theorem depth_of_le {κ μ t : ℝ} (ht : t ≤ κ + μ) : depth κ μ t = κ - t := by
  simp [depth, ht]

theorem depth_mid {κ μ t : ℝ} (h1 : κ + μ ≤ t) (h2 : t ≤ 1 - (κ + μ)) : depth κ μ t = -μ := by
  unfold depth
  split_ifs with h
  · linarith
  · rfl

theorem depth_of_ge {κ μ t : ℝ} (hκ : κ + μ ≤ 1 - (κ + μ)) (ht : 1 - (κ + μ) ≤ t) :
    depth κ μ t = t - (1 - κ) := by
  unfold depth
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

theorem affOff_depth {κ μ : ℝ} (hκ : κ + μ ≤ 1 - (κ + μ)) (a b : ℝ) :
    AffOff (depth κ μ) {κ + μ, 1 - (κ + μ)} a b := by
  have h1 : AffOff (fun t : ℝ => if t ≤ 1 - (κ + μ) then -μ else t - (1 - κ))
      (insert (1 - (κ + μ)) ∅) a b :=
    AffOff.ite (affOff_const (-μ) ∅ a b)
      (affOff_of_eq (f := fun t => t - (1 - κ)) (-(1 - κ)) 1 0
        (fun t => by rw [smul_eq_mul]; ring) ∅ a b) (by ring)
  have h2 := AffOff.ite (c := κ + μ)
    (affOff_of_eq (f := fun t => κ - t) κ (-1) 0 (fun t => by rw [smul_eq_mul]; ring) _ a b) h1
    (by simp only [hκ, ↓reduceIte]; ring)
  refine (show AffOff (depth κ μ) _ a b from h2).mono fun x hx => ?_
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
  simp [hx]

/-- The lift weight: `0` up to `t₂`, `1` from `t₃` on, affine in between. -/
def liftW (t₂ t₃ t : ℝ) : ℝ := max 0 (min 1 ((t - t₂) / (t₃ - t₂)))

theorem liftW_of_le {t₂ t₃ t : ℝ} (h : t₂ < t₃) (ht : t ≤ t₂) : liftW t₂ t₃ t = 0 := by
  rw [liftW, clamp_eq_ite h]; simp [ht]

theorem liftW_of_ge {t₂ t₃ t : ℝ} (h : t₂ < t₃) (ht : t₃ ≤ t) : liftW t₂ t₃ t = 1 := by
  rw [liftW, clamp_eq_ite h]
  split_ifs with h1 h2
  · linarith
  · rw [show t = t₃ by linarith, div_self (sub_pos.2 h).ne']
  · rfl

theorem liftW_mem {t₂ t₃ : ℝ} (t : ℝ) : liftW t₂ t₃ t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem affOff_liftW {t₂ t₃ : ℝ} (h : t₂ < t₃) (a b : ℝ) :
    AffOff (liftW t₂ t₃) {t₂, t₃} a b :=
  affOff_clamp h a b

theorem affOff_liftW_rev {t₂ t₃ : ℝ} (h : t₂ < t₃) (a b : ℝ) :
    AffOff (fun t => liftW t₂ t₃ (1 - t)) {1 - t₃, 1 - t₂} a b := by
  have h1 := (affOff_clamp h (1 - b) (1 - a)).comp_affine (s₀ := 1) (ω := -1) (a := a) (b := b)
    (by norm_num) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have e : (fun t : ℝ => max 0 (min 1 ((1 + -1 * t - t₂) / (t₃ - t₂)))) =
      fun t => liftW t₂ t₃ (1 - t) := funext fun t => by rw [liftW]; ring_nf
  rw [e] at h1
  refine h1.mono fun x hx => ?_
  simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton]; right; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton]; left; ring

/-! ### The rails -/

/-- The `c`-rail: near `X` the midpoint of `A₀` and `A₂` lifted towards `c'`, in the middle the
segment `c' + (t - t₃) e'`, near `Y` the midpoint lifted towards `c'' = c' + (1 - 2t₃) e'`. -/
def cRail (A₀ A₂ : ℝ → V) (t₂ t₃ : ℝ) (c' e' : V) (t : ℝ) : V :=
  if t ≤ t₃ then
    (1 / 2 : ℝ) • (A₀ t + A₂ t) + liftW t₂ t₃ t • (c' - (1 / 2 : ℝ) • (A₀ t₃ + A₂ t₃))
  else if t ≤ 1 - t₃ then c' + (t - t₃) • e'
  else (1 / 2 : ℝ) • (A₀ t + A₂ t) + liftW t₂ t₃ (1 - t) •
    (c' + (1 - 2 * t₃) • e' - (1 / 2 : ℝ) • (A₀ (1 - t₃) + A₂ (1 - t₃)))

/-- The four rails of the core: `α`, the `c`-rail, and the two slab rails. -/
def coreRail (α βs nf : ℝ → V) (κ μ t₂ t₃ : ℝ) (c' e' : V) (i : ℕ) (t : ℝ) : V :=
  match i with
  | 0 => α t
  | 1 => cRail α (fun t => βs t + depth κ μ t • nf t) t₂ t₃ c' e' t
  | 2 => βs t + depth κ μ t • nf t
  | _ => βs t + (depth κ μ t + 2 * μ) • nf t

/-- The breakpoints of the rails: those of the data and the corners of the depth and the lift. -/
def coreBreaks (B : Finset ℝ) (κ μ t₂ t₃ : ℝ) : Finset ℝ :=
  B ∪ {κ + μ, 1 - (κ + μ), t₂, t₃, 1 - t₃, 1 - t₂}

theorem affOff_cRail {A₀ A₂ : ℝ → V} {B : Finset ℝ} {a b t₂ t₃ : ℝ} (hA₀ : AffOff A₀ B a b)
    (hA₂ : AffOff A₂ B a b) (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (c' e' : V) :
    AffOff (cRail A₀ A₂ t₂ t₃ c' e') (B ∪ {t₂, t₃, 1 - t₃, 1 - t₂}) a b := by
  set B' := B ∪ {t₂, t₃, 1 - t₃, 1 - t₂} with hB'
  have hBB : B ⊆ B' := Finset.subset_union_left
  have hmid : AffOff (fun t => (1 / 2 : ℝ) • (A₀ t + A₂ t)) B' a b :=
    (affOff_const (1 / 2 : ℝ) B' a b).smul ((hA₀.mono hBB).add (hA₂.mono hBB))
      fun _ _ _ _ _ _ => .inl fun _ _ => rfl
  have hl : AffOff (liftW t₂ t₃) B' a b := (affOff_liftW h₂₃ a b).mono (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hB'])
  have hr : AffOff (fun t => liftW t₂ t₃ (1 - t)) B' a b := (affOff_liftW_rev h₂₃ a b).mono (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hB'])
  have hL := hmid.add (hl.smul_const (c' - (1 / 2 : ℝ) • (A₀ t₃ + A₂ t₃)))
  have hR := hmid.add (hr.smul_const
    (c' + (1 - 2 * t₃) • e' - (1 / 2 : ℝ) • (A₀ (1 - t₃) + A₂ (1 - t₃))))
  have hS : AffOff (fun t => c' + (t - t₃) • e') B' a b := affOff_of_eq c' e' t₃ (fun _ => rfl) _ a b
  have hin := AffOff.ite (c := 1 - t₃) hS hR (by
    rw [sub_sub_cancel, liftW_of_ge h₂₃ le_rfl, one_smul]
    module)
  have hout := AffOff.ite (c := t₃) (hL.mono (Finset.subset_insert _ _)) hin (by
    simp only [h₃, ↓reduceIte]
    rw [liftW_of_ge h₂₃ le_rfl, one_smul, sub_self, zero_smul, add_zero]
    abel)
  refine (show AffOff (cRail A₀ A₂ t₂ t₃ c' e') _ a b from hout).mono fun x hx => ?_
  simp only [Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · simp [hB']
  · simp [hB']
  · exact hx

theorem affOff_coreRail {α βs nf : ℝ → V} {B : Finset ℝ} {a b κ μ t₂ t₃ : ℝ} {nX nY : V}
    (hα : AffOff α B a b) (hβ : AffOff βs B a b) (hn : AffOff nf B a b)
    (hnX : ∀ t ∈ Icc a t₂, nf t = nX) (hnY : ∀ t ∈ Icc (1 - t₂) b, nf t = nY)
    (hκ : κ + μ ≤ t₂) (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (c' e' : V) (i : ℕ) :
    AffOff (coreRail α βs nf κ μ t₂ t₃ c' e' i) (coreBreaks B κ μ t₂ t₃) a b := by
  have hκ' : κ + μ ≤ 1 - (κ + μ) := by linarith
  have hBB : B ⊆ coreBreaks B κ μ t₂ t₃ := Finset.subset_union_left
  have hd : AffOff (depth κ μ) (coreBreaks B κ μ t₂ t₃) a b := (affOff_depth hκ' a b).mono (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [coreBreaks])
  -- on every piece, either the depth or the normal is constant
  have hc : ∀ (φ : ℝ → ℝ), (∀ t, κ + μ ≤ t → t ≤ 1 - (κ + μ) → φ t = φ (κ + μ)) →
      ∀ p q, a ≤ p → p < q → q ≤ b → (∀ x ∈ coreBreaks B κ μ t₂ t₃, x ≤ p ∨ q ≤ x) →
        (∀ x ∈ Icc p q, φ x = φ p) ∨ ∀ x ∈ Icc p q, nf x = nf p := by
    intro φ hφ p q hp hpq hq hB
    rcases hB t₂ (by simp [coreBreaks]) with h2 | h2
    · rcases hB (1 - t₂) (by simp [coreBreaks]) with h3 | h3
      · exact .inr fun x hx => by
          rw [hnY x ⟨h3.trans hx.1, hx.2.trans hq⟩, hnY p ⟨h3, hpq.le.trans hq⟩]
      · exact .inl fun x hx => by
          rw [hφ x (by linarith [hx.1]) (by linarith [hx.2]), hφ p (by linarith) (by linarith)]
    · exact .inr fun x hx => by
        rw [hnX x ⟨hp.trans hx.1, hx.2.trans h2⟩, hnX p ⟨hp, hpq.le.trans h2⟩]
  have hA₂ : AffOff (fun t => βs t + depth κ μ t • nf t) (coreBreaks B κ μ t₂ t₃) a b :=
    (hβ.mono hBB).add (hd.smul (hn.mono hBB) (hc _ fun t h1 h2 => by
      rw [depth_mid h1 h2, depth_mid le_rfl hκ']))
  have hA₃ : AffOff (fun t => βs t + (depth κ μ t + 2 * μ) • nf t) (coreBreaks B κ μ t₂ t₃) a b :=
    (hβ.mono hBB).add ((hd.add (affOff_const (2 * μ) _ a b)).smul (hn.mono hBB)
      (hc _ fun t h1 h2 => by rw [depth_mid h1 h2, depth_mid le_rfl hκ']))
  match i with
  | 0 => exact hα.mono hBB
  | 1 =>
    refine (affOff_cRail (hα.mono hBB) hA₂ h₂₃ h₃ c' e').mono fun x hx => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [coreBreaks]
  | 2 => exact hA₂
  | i + 3 => exact hA₃

/-- **The rails with common breakpoints.** On one partition `a = τ₀ < ⋯ < τ_N = b` with a positive
gap, through the corners of the rails and through the points of `E` in `[a, b]`, all four rails are
affine with slopes `sl k i`. -/
theorem exists_core_pieces {α βs nf : ℝ → V} {B : Finset ℝ} {a b κ μ t₂ t₃ : ℝ} {nX nY : V}
    (hab : a < b) (hα : AffOff α B a b) (hβ : AffOff βs B a b) (hn : AffOff nf B a b)
    (hnX : ∀ t ∈ Icc a t₂, nf t = nX) (hnY : ∀ t ∈ Icc (1 - t₂) b, nf t = nY)
    (hκ : κ + μ ≤ t₂) (h₂₃ : t₂ < t₃) (h₃ : t₃ ≤ 1 - t₃) (c' e' : V) (E : Finset ℝ) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (g : ℝ) (sl : ℕ → ℕ → V), 0 < N ∧ 0 < g ∧
      (∀ k < N, g ≤ τ (k + 1) - τ k) ∧ τ 0 = a ∧ τ N = b ∧ (∀ k, τ k ∈ Icc a b) ∧
      (∀ x ∈ coreBreaks B κ μ t₂ t₃ ∪ E, x ∈ Icc a b → ∃ k ≤ N, τ k = x) ∧
      (∀ k < N, ∀ x ∈ coreBreaks B κ μ t₂ t₃ ∪ E, x ≤ τ k ∨ τ (k + 1) ≤ x) ∧
      ∀ k < N, ∀ i ≤ 3, ∀ t ∈ Icc (τ k) (τ (k + 1)),
        coreRail α βs nf κ μ t₂ t₃ c' e' i t =
          coreRail α βs nf κ μ t₂ t₃ c' e' i (τ k) + (t - τ k) • sl k i := by
  obtain ⟨N, τ, g, hN, hg, hgap, hτ0, hτN, hτI, hpts, hcons⟩ :=
    exists_partition (coreBreaks B κ μ t₂ t₃ ∪ E) hab
  have hτ : ∀ k < N, τ k < τ (k + 1) := fun k hk => by linarith [hgap k hk]
  have hsl : ∀ i : ℕ, ∃ s : ℕ → V, ∀ k < N, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      coreRail α βs nf κ μ t₂ t₃ c' e' i t =
        coreRail α βs nf κ μ t₂ t₃ c' e' i (τ k) + (t - τ k) • s k := fun i =>
    ((affOff_coreRail hα hβ hn hnX hnY hκ h₂₃ h₃ c' e' i).mono
      Finset.subset_union_left).exists_slopes hτ hτI hcons
  choose s hs using hsl
  exact ⟨N, τ, g, fun k i => s i k, hN, hg, hgap, hτ0, hτN, hτI, hpts, hcons,
    fun k hk i _ t ht => hs i k hk t ht⟩

end InjMove

end TopComb
