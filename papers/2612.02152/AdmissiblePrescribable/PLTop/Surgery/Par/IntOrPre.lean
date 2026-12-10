module

public import AdmissiblePrescribable.PLTop.Surgery.Par.IntOr
public import AdmissiblePrescribable.PLTop.Surgery.SPre

@[expose] public section

/-!
# Clause 4 for the instantiation, from the end frames of `Pre` (C1♭)

Near `X` the new sheet is `F` itself (clause 1). In the box frame `B_X = [α_X | H_X | e]`,
`F (u_X + B_X x) = X + LFX (α_X m + H_X z + t e)` for `x = (m, z, t)` (`Pre.hFX`). Its
intersection with `G` near `X` is the plane `{t = 0, z = 0}`. So near `w_X`
the frame of `δ` is `α_X ∘ M_X` for some `M_X : ℝ^k → ℝ^k`: the `m`-Jacobian of `δ` in box
coordinates, up to the factor `ε₁`. Likewise at `Y`, with `B_Y = [α_Y | H_Y | e]`.

In chart form (`Par/IntOr.lean`) the fibre frame is `S.N₀ = LFX [-e | H_X]` at `X` and
`S.Nend = LFY [e | H_Y]` at `Y`. The fibre coordinate is `(−t, z)` at `X` and `(t, z)` at `Y`, so
`coordSign` flips. With positive box frames and positive fibre frames at both ends (the flips
`MFrames.exists_flipped_frames`), the orientations at the two ends agree exactly when the
`m`-Jacobians have opposite orientations: the U-turn of `δ` (`Par/S6Strip.lean`).

* `S7.coordSign_comp_left`, `S7.coordSign_ne_zero`: two facts about `coordSign`.
* `Pre.EndFrames`: the δ-data that the new ball provides (`M_X`, `M_Y`, opposite signs).
* `Pre.intOr_ends`: the equality of clause 4.
-/

noncomputable section

open Matrix

namespace AdmissiblePrescribable

namespace S7

/-- Composing the fibre coordinate with `W` multiplies `coordSign` by `sign det W`. -/
theorem coordSign_comp_left {p k r : ℕ} (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ)
    (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ) (W : (Fin r → ℝ) →ₗ[ℝ] Fin r → ℝ) :
    coordSign P (W ∘ₗ V) = sg (LinearMap.det W) * coordSign P V := by
  unfold coordSign
  by_cases hp : k + r = p
  · rw [dite_eq_left hp, dite_eq_left hp, ← sg_mul]
    set h : Fin p ≃ Fin k ⊕ Fin r := (finCongr hp.symm).trans finSumFinEquiv.symm
    rw [show (⇑finSumFinEquiv.symm ∘ Fin.cast hp.symm : Fin p → Fin k ⊕ Fin r) = ⇑h from rfl]
    have e : fromRows (LinearMap.toMatrix' P) (LinearMap.toMatrix' (W ∘ₗ V)) =
        fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 (LinearMap.toMatrix' W) *
          fromRows (LinearMap.toMatrix' P) (LinearMap.toMatrix' V) := by
      rw [fromBlocks_mul_fromRows, LinearMap.toMatrix'_comp]; simp
    rw [e, submatrix_mul _ _ h h id h.bijective, det_mul, det_submatrix_equiv_self,
      det_fromBlocks_zero₂₁, det_one, one_mul, LinearMap.det_toMatrix']
  · simp [dite_eq_right hp]

/-- `coordSign P V ≠ 0` when `(P, V)` is injective. -/
theorem coordSign_ne_zero {p k r : ℕ} (hp : k + r = p) (P : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ)
    (V : (Fin p → ℝ) →ₗ[ℝ] Fin r → ℝ) (hinj : ∀ x, P x = 0 → V x = 0 → x = 0) :
    coordSign P V ≠ 0 := by
  unfold coordSign
  rw [dite_eq_left hp]
  set h : Fin p ≃ Fin k ⊕ Fin r := (finCongr hp.symm).trans finSumFinEquiv.symm
  rw [show (⇑finSumFinEquiv.symm ∘ Fin.cast hp.symm : Fin p → Fin k ⊕ Fin r) = ⇑h from rfl]
  refine sg_ne_zero fun h0 => ?_
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine hx0 (hinj x ?_ ?_)
  · ext i
    have := congrFun hx (h.symm (Sum.inl i))
    rw [← LinearMap.toMatrix'_mulVec]
    simpa [mulVec, dotProduct] using this
  · ext i
    have := congrFun hx (h.symm (Sum.inr i))
    rw [← LinearMap.toMatrix'_mulVec]
    simpa [mulVec, dotProduct] using this

end S7

namespace SBox

namespace Pre

open S7

variable {k nN q d p : ℕ} (P : Pre k nN q d p)

/-! ### Coordinates of the box frames: `x = (m, z, t)` in the column order of `blk`/`catC` -/

/-- The `m`-coordinate. -/
def boxM : (Fin p → ℝ) →ₗ[ℝ] Fin k → ℝ :=
  LinearMap.funLeft ℝ ℝ fun i => (blkEquiv P.hp).symm (Sum.inl ((blkEquiv rfl).symm (Sum.inl i)))

/-- The `z`-coordinate. -/
def boxZ : (Fin p → ℝ) →ₗ[ℝ] Fin nN → ℝ :=
  LinearMap.funLeft ℝ ℝ fun i => (blkEquiv P.hp).symm (Sum.inl ((blkEquiv rfl).symm (Sum.inr i)))

/-- The `t`-coordinate. -/
def boxT : (Fin p → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ((blkEquiv P.hp).symm (Sum.inr 0))

/-- The fibre coordinate `(s t, z)` (`s = −1` at `X`, `s = 1` at `Y`). -/
def fib (s : ℝ) : (Fin p → ℝ) →ₗ[ℝ] Fin (nN + 1) → ℝ where
  toFun x := Fin.cons (s * P.boxT x) (P.boxZ x)
  map_add' x y := by
    ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [mul_add]
  map_smul' c x := by
    ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp; ring

/-- The embedding of the `m`-coordinate. -/
def boxEmb : (Fin k → ℝ) →ₗ[ℝ] Fin p → ℝ where
  toFun m := Sum.elim (Sum.elim m 0 ∘ blkEquiv rfl) 0 ∘ blkEquiv P.hp
  map_add' x y := by
    ext j
    simp only [Function.comp_apply, Pi.add_apply]
    rcases blkEquiv P.hp j with c | c
    · simp only [Sum.elim_inl, Function.comp_apply]
      rcases blkEquiv (rfl : k + nN = k + nN) c with i | i <;> simp
    · simp
  map_smul' a x := by
    ext j
    simp only [Function.comp_apply, Pi.smul_apply, RingHom.id_apply]
    rcases blkEquiv P.hp j with c | c
    · simp only [Sum.elim_inl, Function.comp_apply]
      rcases blkEquiv (rfl : k + nN = k + nN) c with i | i <;> simp
    · simp

theorem boxM_emb (m : Fin k → ℝ) : P.boxM (P.boxEmb m) = m := by
  ext i; simp [boxM, boxEmb]

theorem boxZ_emb (m : Fin k → ℝ) : P.boxZ (P.boxEmb m) = 0 := by
  ext i; simp [boxZ, boxEmb]

theorem boxT_emb (m : Fin k → ℝ) : P.boxT (P.boxEmb m) = 0 := by
  simp [boxT, boxEmb]

/-- A box frame in coordinates. -/
theorem blk_mulVec_box (A : Matrix (Fin p) (Fin k) ℝ) (H : Matrix (Fin p) (Fin nN) ℝ)
    (x : Fin p → ℝ) :
    blk P.hp (catC rfl A H) (colOf P.e) *ᵥ x =
      A *ᵥ P.boxM x + H *ᵥ P.boxZ x + P.boxT x • P.e := by
  conv_lhs => rw [eq_elim_blkEquiv P.hp x]
  rw [blk_mulVec]
  set c : Fin (k + nN) → ℝ := fun i => x ((blkEquiv P.hp).symm (Sum.inl i))
  rw [eq_elim_blkEquiv (rfl : k + nN = k + nN) c, catC_mulVec]
  congr 1
  ext a
  simp [colOf, mulVec, dotProduct, boxT, mul_comm]

/-- The δ-data at the ends (provided by the new ball, `Par/AsmDelta.lean`). Near `w_X` the frame of
`δ` is `α_X ∘ M_X`, with `M_X` the `m`-Jacobian of `δ` in box coordinates (up to `ε₁`). Likewise at
`w_Y`. The U-turn reverses the orientation of the `m`-parametrisation. -/
structure EndFrames where
  /-- the `m`-Jacobian at `w_X` -/
  MX : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ
  /-- the `m`-Jacobian at `w_Y` -/
  MY : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ
  /-- the U-turn -/
  hflip : sg (LinearMap.det MY) = -sg (LinearMap.det MX)

/-- Positive scaling does not change the orientation. -/
theorem sg_det_smul_pos {k : ℕ} {ε : ℝ} (hε : 0 < ε) (M : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) :
    sg (LinearMap.det (ε • M)) = sg (LinearMap.det M) := by
  rw [LinearMap.det_smul, sg_mul, Module.finrank_fin_fun]
  simp [sg, sign_pos (pow_pos hε k)]

/-- `EndFrames` from scaled `m`-Jacobians `ε • MX`, `ε • MY` (`ε > 0`, e.g. `ε₁`) with opposite
orientations; this is the form of `Par/S6Delta.lean` (`MX = diagL cX`, `MY = diagL cY`). -/
def EndFrames.ofSmul {ε : ℝ} (hε : 0 < ε) (MX MY : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ)
    (h : sg (LinearMap.det MY) = -sg (LinearMap.det MX)) : EndFrames (k := k) where
  MX := ε • MX
  MY := ε • MY
  hflip := by rw [sg_det_smul_pos hε, sg_det_smul_pos hε, h]

/-- `EndFrames` precomposed with the turn `R`: the frames `α ∘ R ∘ M` (the flip survives any
`R`). -/
def EndFrames.comp (E : EndFrames (k := k)) (R : Matrix (Fin k) (Fin k) ℝ) :
    EndFrames (k := k) where
  MX := Matrix.toLin' R ∘ₗ E.MX
  MY := Matrix.toLin' R ∘ₗ E.MY
  hflip := by
    rw [LinearMap.det_comp, LinearMap.det_comp, sg_mul, sg_mul, LinearMap.det_toLin', E.hflip]
    ring

/-- **Clause 4 for the instantiation.** With positive box frames and positive fibre frames at both
ends (the flips `MFrames.exists_flipped_frames`), and `δ`-frames `α_X M_X`, `α_Y M_Y` whose
`m`-Jacobians have opposite orientations, the intersection orientations at `X` and `Y` agree. -/
theorem intOr_ends (E : EndFrames (k := k)) (hBX : 0 < (blk P.hp (catC rfl P.αX P.HX) (colOf P.e)).det)
    (hBY : 0 < (blk P.hp (catC rfl P.αY P.HY) (colOf P.e)).det)
    (hNX : 0 < (blk P.hd P.S.N₀ (LinearMap.toMatrix' P.LGX)).det)
    (hNY : 0 < (blk P.hd P.S.Nend (LinearMap.toMatrix' P.LGY)).det)
    (hGX : Function.Injective P.LGX) (hGY : Function.Injective P.LGY) :
    intOr P.LFX P.LGX (Matrix.toLin' P.αX ∘ₗ E.MX) (Matrix.toLin' P.βX ∘ₗ E.MX) =
      intOr P.LFY P.LGY (Matrix.toLin' P.αY ∘ₗ E.MY) (Matrix.toLin' P.βY ∘ₗ E.MY) := by
  have hk : k + d = q + p := by have := P.hp; have := P.hd; omega
  have hd' : q + (nN + 1) = d := by have := P.hd; omega
  have hp' : k + (nN + 1) = p := by have := P.hp; omega
  set BX := blk P.hp (catC rfl P.αX P.HX) (colOf P.e)
  set BY := blk P.hp (catC rfl P.αY P.HY) (colOf P.e)
  set TX := Matrix.toLinearEquiv' BX (invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hBX.ne'))
  set TY := Matrix.toLinearEquiv' BY (invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hBY.ne'))
  have hTXa : ∀ x, TX x = BX *ᵥ x := fun x => rfl
  have hTYa : ∀ x, TY x = BY *ᵥ x := fun x => rfl
  have hTXl : ∀ x, (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) x = BX *ᵥ x := fun x => rfl
  have hTYl : ∀ x, (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) x = BY *ᵥ x := fun x => rfl
  have hTX : (TX : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ (P.boxEmb ∘ₗ E.MX) =
      Matrix.toLin' P.αX ∘ₗ E.MX := LinearMap.ext fun m => by
    simp [hTXa, BX, blk_mulVec_box, boxM_emb, boxZ_emb, boxT_emb]
  have hTY : (TY : (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ) ∘ₗ (P.boxEmb ∘ₗ E.MY) =
      Matrix.toLin' P.αY ∘ₗ E.MY := LinearMap.ext fun m => by
    simp [hTYa, BY, blk_mulVec_box, boxM_emb, boxZ_emb, boxT_emb]
  have hdT : ∀ (B : Matrix (Fin p) (Fin p) ℝ) (hB : 0 < B.det) (h : Invertible B),
      sg (LinearMap.det ((Matrix.toLinearEquiv' B h : (Fin p → ℝ) ≃ₗ[ℝ] Fin p → ℝ) :
        (Fin p → ℝ) →ₗ[ℝ] Fin p → ℝ)) = 1 := by
    intro B hB h
    rw [Matrix.toLinearEquiv'_apply, LinearMap.det_toLin']
    simp [sg, sign_pos hB]
  have hfibV : ∀ x, P.fib (-1) x = Matrix.toLin' (diagonal (Fin.cons (-1) 1)) (P.fib 1 x) := by
    intro x
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [fib, mulVec_diagonal]
  have hfib : P.fib (-1) = Matrix.toLin' (diagonal (Fin.cons (-1) 1)) ∘ₗ P.fib 1 :=
    LinearMap.ext hfibV
  have hdiag : sg (LinearMap.det (Matrix.toLin' (diagonal (Fin.cons (-1 : ℝ) 1) :
      Matrix (Fin (nN + 1)) (Fin (nN + 1)) ℝ))) = -1 := by
    rw [LinearMap.det_toLin', det_diagonal, Fin.prod_univ_succ]
    simp [sg]
  have hinj : ∀ (s : ℝ) (A : Matrix (Fin p) (Fin k) ℝ) (H : Matrix (Fin p) (Fin nN) ℝ),
      s ≠ 0 → (blk P.hp (catC rfl A H) (colOf P.e)).det ≠ 0 →
      ∀ x, P.boxM x = 0 → P.fib s x = 0 → x = 0 := by
    intro s A H hs hdet x hm hf
    have hz : P.boxZ x = 0 := by
      ext j; simpa [fib] using congrFun hf j.succ
    have ht : P.boxT x = 0 := by
      have := congrFun hf 0
      simp [fib] at this
      exact this.resolve_left hs
    by_contra hx
    exact hdet (exists_mulVec_eq_zero_iff.1 ⟨x, hx, by rw [blk_mulVec_box, hm, hz, ht]; simp⟩)
  have hcs : coordSign P.boxM (P.fib 1) ≠ 0 :=
    coordSign_ne_zero hp' _ _ (hinj 1 P.αY P.HY one_ne_zero hBY.ne')
  have hN0 : Matrix.toLin' P.S.N₀ = P.LFX ∘ₗ Matrix.toLin' (ncol (-1) P.e P.HX) := by
    rw [P.hS0, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  have hN1 : Matrix.toLin' P.S.Nend = P.LFY ∘ₗ Matrix.toLin' (ncol 1 P.e P.HY) := by
    rw [P.hS1, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  have key := intOr_eq_of_chart_proj hk hd' P.LFX P.LFY P.LGX P.LGY (Matrix.toLin' P.S.N₀)
    (Matrix.toLin' P.S.Nend) TX TY (Matrix.toLin' P.βX ∘ₗ P.boxM) (Matrix.toLin' P.βY ∘ₗ P.boxM)
    (P.fib (-1)) (P.fib 1) P.boxM P.boxM (P.boxEmb ∘ₗ E.MX) (P.boxEmb ∘ₗ E.MY)
    (Matrix.toLin' P.βX ∘ₗ E.MX) (Matrix.toLin' P.βY ∘ₗ E.MY)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, hTXl, BX, blk_mulVec_box, hN0,
        Matrix.toLin'_apply, ncol_mulVec, map_add, map_smul]
      rw [P.hαβX (P.boxM x)]
      simp [fib]
      abel_nf)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, hTYl, BY, blk_mulVec_box, hN1,
        Matrix.toLin'_apply, ncol_mulVec, map_add, map_smul]
      rw [P.hαβY (P.boxM x)]
      simp [fib]
      abel_nf)
    (LinearMap.ext fun m => by
      ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [fib, boxZ_emb, boxT_emb])
    (LinearMap.ext fun m => by
      ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [fib, boxZ_emb, boxT_emb])
    hGX hGY
    (by rw [hTX]; exact LinearMap.ext fun m => by simpa using P.hαβX (E.MX m))
    (by rw [hTY]; exact LinearMap.ext fun m => by simpa using P.hαβY (E.MY m))
    (coordSign_ne_zero hp' _ _ (hinj (-1) P.αX P.HX (by norm_num) hBX.ne')) hcs
    (by
      rw [sign₂_eq_sign_det P.hd, sign₂_eq_sign_det P.hd, LinearMap.toMatrix'_toLin',
        LinearMap.toMatrix'_toLin', sign_pos hNX, sign_pos hNY])
    (by
      have hMX : P.boxM ∘ₗ (P.boxEmb ∘ₗ E.MX) = E.MX := LinearMap.ext fun m => by simp [boxM_emb]
      have hMY : P.boxM ∘ₗ (P.boxEmb ∘ₗ E.MY) = E.MY := LinearMap.ext fun m => by simp [boxM_emb]
      rw [hMX, hMY, hdT _ hBX, hdT _ hBY, hfib, coordSign_comp_left, hdiag, E.hflip]
      ring)
  rwa [hTX, hTY] at key

/-- **Clause 4 for the instantiation, from `Pre`'s own frame facts** (`hdetBX`, `hdetBY`,
`hfibX`, `hfibY`, `hLGXi`, `hLGYi`). Only the δ-data `E` remains. -/
theorem intOr_ends' (E : EndFrames (k := k)) :
    intOr P.LFX P.LGX (Matrix.toLin' P.αX ∘ₗ E.MX) (Matrix.toLin' P.βX ∘ₗ E.MX) =
      intOr P.LFY P.LGY (Matrix.toLin' P.αY ∘ₗ E.MY) (Matrix.toLin' P.βY ∘ₗ E.MY) :=
  P.intOr_ends E P.hdetBX P.hdetBY (by rw [P.hS0]; exact P.hfibX) (by rw [P.hS1]; exact P.hfibY)
    P.hLGXi P.hLGYi

end Pre

end SBox

end AdmissiblePrescribable
