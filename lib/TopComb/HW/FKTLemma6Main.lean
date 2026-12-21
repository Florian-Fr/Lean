module

public import TopComb.HW.FKTL6Base
public import TopComb.HW.FKTL6Cone
public import TopComb.HW.FKTL6DMSucc
public import TopComb.HW.FKTLemma6

@[expose] public section

/-!
# Weber's Lemma 6 (W7)

Weber's Lemma 6 ([We67, §6]) moves the embedding `f₁` on the closed star of `σ^p` so that
1) `f₂'(B₁ᵖ) ∩ f₂'(B₁^q) = f₂'(σ^r)` and 2) `f₂'(B₂ᵖ) ∩ f₂'(τ₂) = ∅`. This file assembles it from
the conclusion of Lemma 5 (`WeberLemma5Props`, the interface of W4), the structure of `f` near
Weber's neighbourhood `N` (`WeberTubeForm`, the form of W1, W2 used here), the disjoining move
(`exists_disjoiningMove_zero`, `exists_disjoiningMove_succ`), the move on
`W = J ∪ (J' * c)` (`exists_weberMove`) and the pieces of `HW/FKTLemma6.lean`
(`starMove`, `winv_starMove`, `clean_starMove`, `weber_lemma6_one`, `weber_lemma6_two`).

* `TubeFrame.link_inter_joinSet_base`: a point of the link sphere in `∂Δ_λ * X` lies in `X`.
* `IsGaugeAt.move_cone`: a map that is conical on `J' * c` and the identity outside
  `J ∪ (J' * c)` is conical over every point of `{G = 1}`.
* `fix_plBoundary_of_fix_compl`: a map continuous on a ball `J` and the identity on `∂J ∖ Bd`
  fixes `∂Bd`.
* `WeberTubeForm`: the structure of `f` near `N` (cones from `c`, join forms of `f(σ)`, `f(τ)`
  on `∂N`, the outer slice on `∂N`).
* `WeberLemma5Extra`: three properties of the ball `J` of Lemma 5 that Lemma 6 needs beyond
  a)–f): the double points of `f(B₂ᵖ) ∩ f(τ₂)` on `∂J` lie in `∂N`; the images of the faces of
  the star of `σ` not containing `σ` meet `J` only in `∂J` off the interior of `Bd = Δ * B`; the
  image of the star meets the frontier of `W` only there and in the cone over it.
* `exists_lemma6Move`: **the move of Lemma 6**: `Ψ` on `W`, conical on `J' * c`, the identity
  outside `W` and on `∂J` off the interior of `Bd`, with `Ψ(Δ * A) = Δ * A'` (`A'` a proper ball
  of `B` missing `f(Λ_τ)`) and `Ψ(P₀) = P₁` (`P₁ ⊆ J` missing `J ∩ f(τ₂)`).
* `isStarMove_of_move`: the hypotheses `IsStarMove` of `HW/FKTLemma6.lean` for such a move.
* `weber_lemma6`: **Weber's Lemma 6**.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, Lemma 6.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

variable {N d : ℕ}

/-! ### Join coordinates and the cone formula -/

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

/-- **A point of the link sphere in `∂Δ_λ * X` lies in `X`** (`X` in the link sphere). -/
theorem link_inter_joinSet_base {lam δ : ℝ} (hδ : 0 < δ) {X : Set (Fin d → ℝ)}
    (hX : X ⊆ Φ.link δ) : Φ.link δ ∩ joinSet (Φ.base lam) X ⊆ X := by
  rintro y ⟨hyS, hy⟩
  have h0 : Φ.ω y ≠ 0 := fun h => by
    have := hyS.2
    rw [h, norm_zero] at this
    exact hδ.ne this
  obtain ⟨z, hz, hωz, -⟩ := (Φ.mem_joinSet_base hδ hX hy).2 h0
  have hzy : z = y := Φ.eq_of_coords _ _ (fun i => by rw [(hX hz).1 i, hyS.1 i])
    (by rw [hωz, hyS.2, div_self hδ.ne', one_smul])
  exact hzy ▸ hz

end TubeFrame

section Cone

variable {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ} {J J' : Set (Fin d → ℝ)}
  {Ψ : (Fin d → ℝ) → Fin d → ℝ}

/-- A conical map fixes the apex. -/
theorem fix_apex_of_cone (hJ'ne : J'.Nonempty)
    (hcone : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c) :
    Ψ c = c := by
  obtain ⟨y₀, hy₀⟩ := hJ'ne
  have h := hcone y₀ hy₀ 0 ⟨le_rfl, zero_le_one⟩
  simpa using h

/-- **The cone formula off `J'`.** If `Ψ` is conical on `J' * c` and the identity outside
`J ∪ (J' * c)`, where `J ⊆ {G ≥ 1}` and `J' = J ∩ {G = 1}` for a gauge `G` about `c`, then
`Ψ (t z + (1 - t) c) = t Ψ z + (1 - t) c` for every `z` with `G z = 1`. -/
theorem IsGaugeAt.move_cone (hG : IsGaugeAt c G) (hJG : J ⊆ {y | 1 ≤ G y})
    (hJ' : J' = J ∩ {y | G y = 1}) (hJ'ne : J'.Nonempty)
    (hout : ∀ y, y ∉ J ∪ coneSet c J' → Ψ y = y)
    (hcone : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c)
    {z : Fin d → ℝ} (hz : G z = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Ψ (t • z + (1 - t) • c) = t • Ψ z + (1 - t) • c := by
  have hJ'G : ∀ y ∈ J', G y = 1 := by rw [hJ']; exact fun y hy => hy.2
  by_cases hzJ' : z ∈ J'
  · exact hcone z hzJ' t ht
  have hGs : ∀ s ∈ Icc (0 : ℝ) 1, G (s • z + (1 - s) • c) = s := fun s hs => by
    rw [smul_add_eq_lineMap, hG.lineMap z s hs.1, hz, mul_one]
  have hnotW : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → s • z + (1 - s) • c ∉ J ∪ coneSet c J' := by
    intro s hs hs0 hW
    rcases hW with hJ | ⟨y, hy, s', hs', he⟩
    · have h1 : 1 ≤ G (s • z + (1 - s) • c) := hJG hJ
      rw [hGs s hs] at h1
      have hs1 : s = 1 := le_antisymm hs.2 h1
      subst hs1
      simp only [one_smul, sub_self, zero_smul, add_zero] at hJ
      exact hzJ' (hJ' ▸ ⟨hJ, hz⟩)
    · have hyG : G y = 1 := hJ'G y hy
      have h2 : G (s' • y + (1 - s') • c) = s' := by
        rw [smul_add_eq_lineMap, hG.lineMap y s' hs'.1, hyG, mul_one]
      have hss : s = s' := by rw [← hGs s hs, ← h2, he]
      subst hss
      have hzy : z = y := smul_right_injective _ hs0.ne' (by
        simpa using congrArg (· - (1 - s) • c) he)
      exact hzJ' (hzy ▸ hy)
  have hΨz : Ψ z = z := hout z (by
    simpa using hnotW 1 ⟨zero_le_one, le_rfl⟩ one_pos)
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    simpa using fix_apex_of_cone hJ'ne hcone
  · rw [hout _ (hnotW t ht h0), hΨz]

/-- A conical map fixes the cone over its fixed points in `J'`. -/
theorem fix_cone_of_fix {Z : Set (Fin d → ℝ)} (hJ'ne : J'.Nonempty)
    (hcone : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c)
    (hZ : ∀ z ∈ Z, Ψ z = z) : ∀ y ∈ insert c (coneSet c (J' ∩ Z)), Ψ y = y := by
  rintro y (rfl | ⟨z, hz, t, ht, rfl⟩)
  · exact fix_apex_of_cone hJ'ne hcone
  · rw [hcone z hz.1 t ht, hZ z hz.2]

end Cone

/-- **A map continuous on a ball `J` and the identity on `∂J ∖ Bd` fixes `∂Bd`** (`Bd ⊆ ∂J` a
PL ball of codimension `1`; `∂Bd` lies in the closure of `∂J ∖ Bd`). -/
theorem fix_plBoundary_of_fix_compl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : ℕ} {J Bd : Set E} {Ψ : E → E} (hJ : IsPLBallE (M + 1) J)
    (hBd : IsPLBallE M Bd) (hBdJ : Bd ⊆ plBoundary (M + 1) J) (hc : ContinuousOn Ψ J)
    (hfix : ∀ y ∈ plBoundary (M + 1) J, y ∉ Bd → Ψ y = y) :
    ∀ y ∈ plBoundary M Bd, Ψ y = y := by
  have hS : IsPLSphere M (plBoundary (M + 1) J) := hJ.isPLSphere_plBoundary
  obtain ⟨-, -, hCBd⟩ := UKCollar.ballComplementStmt M E _ Bd hS hBd hBdJ
  have hSc : IsClosed (plBoundary (M + 1) J) := hS.isCompact.isClosed
  have hcl : closure (plBoundary (M + 1) J \ Bd) ⊆ J :=
    (closure_minimal sdiff_subset hSc).trans (plBoundary_subset _ _)
  have heq : EqOn Ψ id (closure (plBoundary (M + 1) J \ Bd)) :=
    EqOn.of_subset_closure (fun y (hy : y ∈ plBoundary (M + 1) J \ Bd) => hfix y hy.1 hy.2)
      (hc.mono hcl) continuousOn_id subset_closure subset_rfl
  intro y hy
  rw [← hCBd] at hy
  exact heq hy.1

/-! ### The structure of `f` near `N`, and the extra properties of `J` -/

/-- A face of the closed star of `σ` meets `σ` cleanly (`f` is injective on the faces). -/
theorem clean_of_star {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f)
    {σ T : Finset (Fin (N + 1))} (hst : ∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') : Clean f σ T := by
  obtain ⟨T', hT', hσT', hTT'⟩ := hst
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
  have hxT' : x ∈ face T' := ⟨hx.1, hx.2.trans hσT'⟩
  have hyT' : y ∈ face T' := ⟨hy.1, hy.2.trans hTT'⟩
  obtain rfl := hf.2.1 T' hT' hyT' hxT' hyx
  exact ⟨y, by rw [face_inter]; exact ⟨hx, hy⟩, rfl⟩

section Interfaces

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ}

/-- **The structure of `f` near Weber's neighbourhood used in Lemma 6** (the form of W1, W2 in the
situation of Prop. 7; a statement, used only as a hypothesis). With `c = vcentre a` the centre of
`N = {G ≤ 1}`, `G = Φ.gauge λ δ`, `Δ = Φ.base λ`, `S = Φ.link δ`, `Λ_σ = face σ ∩ f⁻¹ S`,
`Λ_τ = face τ ∩ f⁻¹ S` and `τ₂` the outer slice of `face τ` from `b`:
* `centre`: `c` is the image of a point of `σ` (the barycentre `b` of the common face);
* `cone`: for every face `T` that meets `σ` cleanly or contains `σ ∩ τ`, `f(T) ∩ N` is the cone
  from `c` over `f(T) ∩ ∂N` (`exists_tube_nbhd_of_weber`);
* `cone_sub`: for these faces, that cone lies in `f(T)` (`f` is radial from `b`);
* `join_σ`, `join_τ`: `f(σ) ∩ ∂N = Δ * f(Λ_σ)` and `f(τ) ∩ ∂N ⊆ Δ * f(Λ_τ)` (`join_form`);
* `slice`: the outer slice meets `∂N` only in `f(Λ_τ)` (`f` is radial on the slice). -/
structure WeberTubeForm (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ τ : Finset (Fin (N + 1))) (Φ : TubeFrame a m₀) (lam δ : ℝ) (b : Fin (N + 1) → ℝ) :
    Prop where
  centre : vcentre a ∈ f '' face σ
  cone : ∀ T ∈ K.faces, (Clean f σ T ∨ σ ∩ τ ⊆ T) → ∀ y ∈ f '' face T, Φ.gauge lam δ y ≤ 1 →
    y ∈ insert (vcentre a) (coneSet (vcentre a) (f '' face T ∩ {z | Φ.gauge lam δ z = 1}))
  cone_sub : ∀ T ∈ K.faces, (Clean f σ T ∨ σ ∩ τ ⊆ T) →
    coneSet (vcentre a) (f '' face T ∩ {z | Φ.gauge lam δ z = 1}) ⊆ f '' face T
  join_σ : f '' face σ ∩ {y | Φ.gauge lam δ y = 1} =
    joinSet (Φ.base lam) (f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ})
  join_τ : f '' face τ ∩ {y | Φ.gauge lam δ y = 1} ⊆
    joinSet (Φ.base lam) (f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ})
  slice : f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
      (fun x => Φ.gauge lam δ (f x)) ∩ {y | Φ.gauge lam δ y = 1} ⊆
    f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}

/-- **Three properties of the ball `J` of Lemma 5 used in Lemma 6 beyond a)–f)** (a statement,
used only as a hypothesis; W4 has to provide them). With `Bd = Δ * B`, `W = J ∪ (J' * c)` and
`Z = ∂J ∖ (Bd ∖ ∂Bd)`:
* `double`: the double points `f(B₂ᵖ) ∩ f(τ₂)` on `∂J` lie in `∂N` (then in the interior of `Bd`
  by f) 2)); Lemma 5 e) only places them in `J`;
* `star`: the images of the faces of the star of `σ` not containing `σ` meet `J` only in `Z`
  (so the move fixes them);
* `frontier`: the points of `W` in the closure of the image of the star outside `W` lie in `Z` or
  in the cone from `c` over `J' ∩ Z` (so the move is PL on the image of the star). -/
structure WeberLemma5Extra (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ τ : Finset (Fin (N + 1))) (Φ : TubeFrame a m₀) (lam δ : ℝ) (b : Fin (N + 1) → ℝ)
    (J J' B : Set (Fin d → ℝ)) : Prop where
  double : f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
      f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) ∩ plBoundary d J ⊆ {y | Φ.gauge lam δ y = 1}
  star : ∀ T ∈ K.faces, ¬ σ ⊆ T → (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') →
    J ∩ f '' face T ⊆ plBoundary d J \
      (joinSet (Φ.base lam) B \ plBoundary (d - 1) (joinSet (Φ.base lam) B))
  frontier : (J ∪ coneSet (vcentre a) J') ∩
      closure (f '' starSet K σ \ (J ∪ coneSet (vcentre a) J')) ⊆
    (plBoundary d J \ (joinSet (Φ.base lam) B \ plBoundary (d - 1) (joinSet (Φ.base lam) B))) ∪
      coneSet (vcentre a) (J' ∩ (plBoundary d J \
        (joinSet (Φ.base lam) B \ plBoundary (d - 1) (joinSet (Φ.base lam) B))))

end Interfaces

/-! ### The move of Lemma 6 -/

/-- The properties of the move of Lemma 6 (`exists_lemma6Move`): `Ψ` is PL and injective on
`W = J ∪ (J' * c)`, maps `W` into itself, is the identity outside `W` and on `∂J` off the interior
of `Bd`, is conical on `J' * c`, and carries `Q` onto `Q'` and `P₀` onto `P₁`. -/
structure IsLemma6Move (c : Fin d → ℝ) (J J' Bd Q P₀ Q' P₁ : Set (Fin d → ℝ))
    (Ψ : (Fin d → ℝ) → Fin d → ℝ) : Prop where
  pl : TauCeti.IsPLOn Ψ (J ∪ coneSet c J')
  maps : MapsTo Ψ (J ∪ coneSet c J') (J ∪ coneSet c J')
  inj : Function.Injective Ψ
  out : ∀ y, y ∉ J ∪ coneSet c J' → Ψ y = y
  fix : ∀ y ∈ plBoundary d J, y ∉ Bd \ plBoundary (d - 1) Bd → Ψ y = y
  cone : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c
  image_Q : Ψ '' Q = Q'
  image_P : Ψ '' P₀ = P₁

/-- **The move of Weber's Lemma 6** ([We67, §6]; steps 1–5 of (DM) and the conical
extension). From the conclusion a)–f) of Lemma 5 for `J`, `J'`, `B`, the join forms of
`WeberTubeForm` and `WeberLemma5Extra.double`, in Weber's range (`#σ, #τ ≤ n + 1`,
`3n + 3 ≤ 2d`, `p = #σ - 1 ≥ 2`, `σ ∩ τ` a proper face of both, with `#(σ ∩ τ)` vertices in the
frame): there are a proper ball `A'` of `B` missing `f(Λ_τ)` with `∂A' = ∂(B ∩ f(Λ_σ))`, a ball
`P₁ ⊆ J` missing `J ∩ f(τ₂)`, and a move `Ψ` (`IsLemma6Move`) with `Ψ(Δ * (B ∩ f(Λ_σ))) = Δ * A'`
and `Ψ(J ∩ f(B₂ᵖ)) = P₁`. -/
theorem exists_lemma6Move {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ τ : Finset (Fin (N + 1))} (hστ : ¬ σ ⊆ τ) (hτσ : ¬ τ ⊆ σ)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ} (Φ : TubeFrame a m₀)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {b : Fin (N + 1) → ℝ}
    (hι : Fintype.card ι = #(σ ∩ τ)) {n : ℕ} (hσn : #σ ≤ n + 1) (hτn : #τ ≤ n + 1)
    (hdn : 3 * n + 3 ≤ 2 * d) (hp : 3 ≤ #σ) {r : ℕ} {T : Fin r → Finset (Fin (N + 1))}
    {J J' B : Set (Fin d → ℝ)} (h5 : WeberLemma5Props Φ lam δ f b σ τ T J J' B)
    (hW : WeberTubeForm K f σ τ Φ lam δ b) (hX : WeberLemma5Extra K f σ τ Φ lam δ b J J' B) :
    ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (A' P₁ : Set (Fin d → ℝ)),
      IsLemma6Move (vcentre a) J J' (joinSet (Φ.base lam) B)
        (joinSet (Φ.base lam) (B ∩ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}))
        (J ∩ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)})) (joinSet (Φ.base lam) A') P₁ Ψ ∧
      A' ⊆ B ∧ Disjoint A' (f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}) ∧ P₁ ⊆ J ∧
      Disjoint P₁ (J ∩ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x))) := by
  classical
  obtain ⟨hJG, hJ, hJ'def, hJ', hJ'bd, hDb, hP₀, -, -, hBJ', hB, hBdJ', hf2, hBA, hBAq⟩ := h5
  set G := Φ.gauge lam δ with hGdef
  set c := vcentre a with hcdef
  set Δ := Φ.base lam with hΔdef
  set S := Φ.link δ with hSdef
  set Λσ := f '' {x | x ∈ face σ ∧ f x ∈ S} with hΛσdef
  set Λτ := f '' {x | x ∈ face τ ∧ f x ∈ S} with hΛτdef
  set Bp := f '' (face σ ∩ {x | 1 ≤ G (f x)}) with hBpdef
  set τ₂ := f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S} (fun x => G (f x))
    with hτ₂def
  set Bd := joinSet Δ B with hBddef
  have hjσ : f '' face σ ∩ {y | G y = 1} = joinSet Δ Λσ := hW.join_σ
  have hsl : τ₂ ∩ {y | G y = 1} ⊆ Λτ := hW.slice
  have hdbl : Bp ∩ τ₂ ∩ plBoundary d J ⊆ {y | G y = 1} := hX.double
  have hG : IsGaugeAt c G := Φ.isGaugeAt hlam hδ
  have hΛσS : Λσ ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hΛτS : Λτ ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hBS : B ⊆ S := fun y hy => (hBJ' hy).2
  have hBBd : B ⊆ Bd := fun y hy => Or.inl (Or.inr hy)
  have hJ'J : J' ⊆ J := by rw [hJ'def]; exact inter_subset_left
  have hJ'G : ∀ y ∈ J', G y = 1 := by rw [hJ'def]; exact fun y hy => hy.2
  have hBdJ : Bd ⊆ plBoundary d J := hBdJ'.trans hJ'bd
  have hBpσ : Bp ⊆ f '' face σ := image_mono inter_subset_left
  have hL1 : ∀ X ⊆ S, S ∩ joinSet Δ X ⊆ X := fun X hX => Φ.link_inter_joinSet_base hδ hX
  -- (ii) `∂P₀ ∩ Bd = Δ * A`
  have hP₀Bd : plBoundary (#σ - 1) (J ∩ Bp) ∩ Bd = joinSet Δ (B ∩ Λσ) := by
    rw [← hP₀.2]
    ext y
    constructor
    · rintro ⟨⟨⟨-, hyBp⟩, -⟩, hyBd⟩
      have hyσ : y ∈ f '' face σ ∩ {y | G y = 1} := ⟨hBpσ hyBp, hJ'G y (hBdJ' hyBd)⟩
      rw [hjσ] at hyσ
      exact Φ.inter_joinSet_base hδ hBS hΛσS ⟨hyBd, hyσ⟩
    · intro hy
      have hyBd : y ∈ Bd := joinSet_mono_right inter_subset_left hy
      have hyG : G y = 1 := hJ'G y (hBdJ' hyBd)
      have hyσ : y ∈ f '' face σ ∩ {y | G y = 1} := by
        rw [hjσ]; exact joinSet_mono_right inter_subset_right hy
      obtain ⟨x, hx, hxy⟩ := hyσ.1
      refine ⟨⟨⟨hJ'J (hBdJ' hyBd), ⟨x, ⟨hx, ?_⟩, hxy⟩⟩, hBdJ hyBd⟩, hyBd⟩
      show 1 ≤ G (f x)
      rw [hxy, hyG]
  -- (iii) `Bd ∩ ∂Dᵇ = A_q`
  have hAq : Bd ∩ plBoundary (#τ - #(σ ∩ τ)) (J ∩ τ₂) = B ∩ Λτ := by
    rw [← hDb.2]
    ext y
    constructor
    · rintro ⟨hyBd, ⟨-, hyτ⟩, -⟩
      have hyΛ : y ∈ Λτ := hsl ⟨hyτ, hJ'G y (hBdJ' hyBd)⟩
      exact ⟨hL1 B hBS ⟨hΛτS hyΛ, hyBd⟩, hyΛ⟩
    · rintro ⟨hyB, hyΛ⟩
      refine ⟨hBBd hyB, ⟨hJ'J (hBJ' hyB).1, ?_⟩, hBdJ (hBBd hyB)⟩
      obtain ⟨x, hx, rfl⟩ := hyΛ
      refine ⟨x, ⟨hx.1, (Φ.gauge_of_mem_link hδ hx.2).ge, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩, rfl⟩
      rw [AffineMap.lineMap_apply_one]
      exact hx
  -- (iv) the double points on `∂J` lie in the interior of `B`
  have hab0 : plBoundary (#σ - 1) (J ∩ Bp) ∩ plBoundary (#τ - #(σ ∩ τ)) (J ∩ τ₂) ⊆
      S ∩ (B \ plBoundary (m₀ - 1) B) := by
    rw [← hP₀.2, ← hDb.2]
    rintro y ⟨⟨⟨-, hyBp⟩, hyb⟩, ⟨-, hyτ⟩, -⟩
    have hyG : G y = 1 := hdbl ⟨⟨hyBp, hyτ⟩, hyb⟩
    have hyΛτ : y ∈ Λτ := hsl ⟨hyτ, hyG⟩
    have hyσ : y ∈ joinSet Δ Λσ := by rw [← hjσ]; exact ⟨hBpσ hyBp, hyG⟩
    have hyΛσ : y ∈ Λσ := hL1 Λσ hΛσS ⟨hΛτS hyΛτ, hyσ⟩
    exact ⟨hΛτS hyΛτ, hf2 ⟨hyΛσ, hyΛτ⟩⟩
  have hJ'poly : IsCompactPolyhedron J' := hJ'.isCompactPolyhedron'
  have hcσ : #(σ ∩ τ) < #σ :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h =>
      hστ (h ▸ inter_subset_right)⟩)
  have hcτ : #(σ ∩ τ) < #τ :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun h =>
      hτσ (h ▸ inter_subset_left)⟩)
  have hs1 : 1 ≤ #(σ ∩ τ) := hι ▸ Fintype.card_pos
  have hm₀ := Φ.card_eq
  rw [hι] at hm₀
  -- the common conclusion from the move of `exists_weberMove`
  have hfinish : ∀ (M P : ℕ) (hd : d = M + 1) (Q' P₁ A' : Set (Fin d → ℝ)) (Ψh : _ → _),
      IsPLBallE M Bd → Q' = joinSet Δ A' → A' ⊆ B → Disjoint A' (B ∩ Λτ) → P₁ ⊆ J →
      Disjoint P₁ (J ∩ τ₂) →
      TauCeti.IsPLOn Ψh (J ∪ coneSet c J') → MapsTo Ψh (J ∪ coneSet c J') (J ∪ coneSet c J') →
      Function.Injective Ψh → (∀ y, y ∉ J ∪ coneSet c J' → Ψh y = y) →
      (∀ y ∈ plBoundary d J, y ∉ Bd → Ψh y = y) →
      (∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψh (t • y + (1 - t) • c) = t • Ψh y + (1 - t) • c) →
      Ψh '' joinSet Δ (B ∩ Λσ) = Q' → Ψh '' (J ∩ Bp) = P₁ →
      ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (A' P₁ : Set (Fin d → ℝ)),
        IsLemma6Move c J J' Bd (joinSet Δ (B ∩ Λσ)) (J ∩ Bp) (joinSet Δ A') P₁ Ψ ∧
        A' ⊆ B ∧ Disjoint A' Λτ ∧ P₁ ⊆ J ∧ Disjoint P₁ (J ∩ τ₂) := by
    intro M P hd Q' P₁ A' Ψh hBdM hQ'A' hA'B hA'q hP₁J hP₁D hPL hmaps hinj hout hfix hcone
      hQ hP
    subst hd
    have hfixbd := fix_plBoundary_of_fix_compl hJ hBdM hBdJ (hPL.continuousOn.mono
      Set.subset_union_left) hfix
    refine ⟨Ψh, A', P₁, ⟨hPL, hmaps, hinj, hout, fun y hy hyB => ?_, hcone, hQ'A' ▸ hQ, hP⟩,
      hA'B, ?_, hP₁J, hP₁D⟩
    · by_cases hyBd : y ∈ Bd
      · rw [Nat.add_sub_cancel] at hyB
        exact hfixbd y (by by_contra h; exact hyB ⟨hyBd, h⟩)
      · exact hfix y hy hyBd
    · rw [Set.disjoint_left]
      intro y hy hyq
      exact Set.disjoint_left.1 hA'q hy ⟨hA'B hy, hyq⟩
  rcases (by omega : #(σ ∩ τ) = 1 ∨ 2 ≤ #(σ ∩ τ)) with h1 | h2
  · -- the common face is a vertex: `Δ = ∅`, `Bd = B`
    have hΔ0 : Δ = ∅ := Φ.base_eq_empty (hι.trans h1) lam
    have hBdB : Bd = B := by rw [hBddef, hΔ0, joinSet_empty_left]
    have hjA : ∀ X : Set (Fin d → ℝ), joinSet Δ X = X := fun X => by
      rw [hΔ0, joinSet_empty_left]
    obtain ⟨M, hdM⟩ : ∃ M, d = M + 1 := ⟨d - 1, by omega⟩
    obtain ⟨P, hP⟩ : ∃ P, #σ - 1 = P + 1 := ⟨#σ - 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, #τ - #(σ ∩ τ) = q + 1 := ⟨#τ - 2, by omega⟩
    have hm : m₀ - 1 = M := by omega
    have hσP : #σ - #(σ ∩ τ) - 1 = P := by omega
    have hτq : #τ - #(σ ∩ τ) - 1 = q := by omega
    rw [hm] at hB hab0
    rw [hm, hσP] at hBA
    rw [hm, hτq] at hBAq
    rw [hP] at hP₀ hP₀Bd hab0
    rw [hq] at hDb hAq hab0
    rw [hBdB] at hP₀Bd hAq hBdJ hBdJ'
    rw [hjA] at hP₀Bd
    have hdM' := hdM
    subst hdM
    have hMq : M = q + (M - q) := by omega
    obtain ⟨Q', P₁, hQ', hQ'bd, hQ'dis, hP₁, hP₁D, hP₁bd⟩ :=
      exists_disjoiningMove_zero (b := q) (c := M - q) hMq (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hDb hP₀ hB hBdJ hBA hP₀Bd
        (hAq ▸ hBAq) (fun y hy => ⟨(hab0 hy).2.1, (hab0 hy).2.2⟩)
    obtain ⟨Ψh, -, hPL, -, hmaps, -, -, -, hinj, hout, hfix, hcone, -, hΨQ, hΨP⟩ :=
      exists_weberMove (by omega : 1 ≤ P) (by omega) hG hJ hJG hJ'def hJ'poly hJ'bd hBdJ' hBA
        hQ' hQ'bd.symm hP₀ hP₁ hP₀Bd hP₁bd
    refine hfinish M P rfl Q' P₁ Q' Ψh (hBdB ▸ hB) (hjA Q').symm hQ'.1.2.2 ?_ hP₁.1.2.2 hP₁D
      hPL hmaps hinj hout (fun y hy hyB => hfix y hy (hBdB ▸ hyB)) hcone
      (by rw [hjA]; exact hΨQ) hΨP
    rw [← hAq, Set.disjoint_left]
    exact fun y hy hy' => Set.disjoint_left.1 hQ'dis hy hy'.2
  · -- `r = k + 1 ≥ 1`: `Bd = Δ * B`
    obtain ⟨k, hk⟩ : ∃ k, #(σ ∩ τ) = k + 2 := ⟨#(σ ∩ τ) - 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, #σ - #(σ ∩ τ) - 1 = j := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u, #τ - #(σ ∩ τ) - 1 = u := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', m₀ - 1 = u + c' := ⟨m₀ - 1 - u, by omega⟩
    have hd : d = k + (u + c') + 1 + 1 := by omega
    rw [hc'] at hB hab0
    rw [hc', hj] at hBA
    rw [hc', hu] at hBAq
    rw [show #σ - 1 = k + j + 1 + 1 by omega] at hP₀ hP₀Bd hab0
    rw [show #τ - #(σ ∩ τ) = u + 1 by omega] at hDb hAq hab0
    have hΔs : IsPLSphere k Δ := Φ.isPLSphere_base (hι.trans hk) hlam
    have hinj : IsJoinInj Δ B := Φ.isJoinInj_base hδ hBS
    have hBdball : IsPLBallE (k + (u + c') + 1) Bd := IsPLSphere.joinInt_ball hΔs hB hinj
    subst hd
    have hab : plBoundary (k + j + 1 + 1) (J ∩ Bp) ∩ plBoundary (u + 1) (J ∩ τ₂) ⊆
        Bd \ plBoundary (k + (u + c') + 1) Bd := by
      intro y hy
      obtain ⟨hyS, hyB, hyBb⟩ := hab0 hy
      refine ⟨hBBd hyB, fun h => hyBb ?_⟩
      rw [hBddef, plBoundary_joinSet_sphere hΔs hB hinj] at h
      exact hL1 _ (fun z hz => hBS (plBoundary_subset _ _ hz)) ⟨hyS, h⟩
    obtain ⟨A', P₁, hA', -, hA'q, hQ', hQ'bd, -, hP₁, hP₁D, hP₁bd⟩ :=
      exists_disjoiningMove_succ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hΔs hBA hBAq hinj hDb hP₀ hBdJ hP₀Bd hAq hab
    have hQ := IsProperBallPair.joinSet_sphere hΔs hBA hinj
    obtain ⟨Ψh, -, hPL, -, hmaps, -, -, -, hinj', hout, hfix, hcone, -, hΨQ, hΨP⟩ :=
      exists_weberMove (by omega : 1 ≤ k + j + 1) (by omega) hG hJ hJG hJ'def hJ'poly hJ'bd
        hBdJ' hQ hQ' hQ'bd.symm hP₀ hP₁ hP₀Bd hP₁bd
    exact hfinish (k + (u + c') + 1) (k + j + 1) rfl _ P₁ A' Ψh hBdball rfl hA'.1.2.2 hA'q
      hP₁.1.2.2 hP₁D hPL hmaps hinj' hout hfix hcone hΨQ hΨP

/-! ### `IsStarMove` from the move -/

/-- **The hypotheses `IsStarMove` for the move of Lemma 6.** Let `Ψ` be PL and injective on
`W = J ∪ (J' * c)`, map `W` into itself, be the identity outside `W`, conical on `J' * c`, and fix
a set `Z ⊆ ∂J` (for Lemma 6, `∂J` off the interior of `Bd`). If `f(T) ∩ N` is the cone from `c`
over `f(T) ∩ ∂N` for the faces `T` of the closed star of `σ`, the images of the faces of the star
of `σ` not containing `σ` meet `J` only in `Z`, and the image of the star meets the frontier of
`W` only in `Z` and the cone over `J' ∩ Z`, then `IsStarMove K σ f Ψ W`. -/
theorem isStarMove_of_move {K : Cx N} {σ : Finset (Fin (N + 1))}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f) {c : Fin d → ℝ}
    {G : (Fin d → ℝ) → ℝ} (hG : IsGaugeAt c G) {J J' Z : Set (Fin d → ℝ)}
    (hJ : IsCompactPolyhedron J) (hJ'p : IsCompactPolyhedron J')
    (hJ' : J' = J ∩ {y | G y = 1}) (hJ'ne : J'.Nonempty) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    (hPL : TauCeti.IsPLOn Ψ (J ∪ coneSet c J'))
    (hmaps : MapsTo Ψ (J ∪ coneSet c J') (J ∪ coneSet c J')) (hinj : Function.Injective Ψ)
    (hout : ∀ y, y ∉ J ∪ coneSet c J' → Ψ y = y)
    (hcone : ∀ y ∈ J', ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t • y + (1 - t) • c) = t • Ψ y + (1 - t) • c)
    (hZ : ∀ z ∈ Z, Ψ z = z)
    (hconeK : ∀ T ∈ K.faces, (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') → ∀ y ∈ f '' face T, G y ≤ 1 →
      y ∈ insert c (coneSet c (f '' face T ∩ {z | G z = 1})))
    (hstar : ∀ T ∈ K.faces, ¬ σ ⊆ T → (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') → J ∩ f '' face T ⊆ Z)
    (hfr : (J ∪ coneSet c J') ∩ closure (f '' starSet K σ \ (J ∪ coneSet c J')) ⊆
      Z ∪ coneSet c (J' ∩ Z)) :
    IsStarMove K σ f Ψ (J ∪ coneSet c J') := by
  classical
  have hJ'J : J' ⊆ J := by rw [hJ']; exact inter_subset_left
  have hfixC := fix_cone_of_fix hJ'ne hcone hZ
  -- the image of the star is a compact polyhedron
  have hfpl : TauCeti.IsPLOn f K.space := (isPLOn_iff_isPiecewiseAffineOn.1 hf.1).isPLOn
  have hss : starSet K σ ⊆ K.space := fun x hx => by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
    exact face_subset_space hT.1 hxT
  have hSp : IsCompactPolyhedron (starSet K σ) := by
    have h : starSet K σ = ⋃ T : {T // T ∈ K.faces ∧ σ ⊆ T}, face T.1 := by
      ext x; simp [starSet]
    rw [h]
    exact IsCompactPolyhedron.iUnion fun T =>
      (convexHull_vtx T.1) ▸ isCompactPolyhedron_convexHull_finset _
  have hY : IsCompactPolyhedron (f '' starSet K σ) := hSp.image (hfpl.mono hss)
  have hW : IsCompactPolyhedron (J ∪ coneSet c J') := hJ.union (isCompactPolyhedron_coneSet hJ'p)
  refine ⟨hinj.injOn, ?_, ?_, fun y _ hy => hout y hy, fun y _ hy => hmaps hy⟩
  · -- PL on the image of the star
    have h := isPLOn_union_of_eq_id hW hY hPL hout fun y hy => by
      rcases hfr hy with hyZ | hyC
      · exact hZ y hyZ
      · exact hfixC y (Or.inr hyC)
    exact TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
      (h.mono Set.subset_union_right) hY.isCompact
  · -- the faces of the star not containing `σ` are fixed
    intro T hT hσT x ⟨hxT, hxs⟩
    obtain ⟨T', ⟨hT', hσT'⟩, hxT'⟩ := mem_iUnion₂.1 hxs
    have hx₀ : x ∈ face (T ∩ T') := by rw [face_inter]; exact ⟨hxT, hxT'⟩
    have hne : (T ∩ T').Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, face_empty_eq] at hx₀
      exact hx₀
    have hT₀ : T ∩ T' ∈ K.faces := K.down_closed T' hT' _ inter_subset_right hne
    have hσT₀ : ¬ σ ⊆ T ∩ T' := fun h => hσT (h.trans inter_subset_left)
    have hfix₀ := hstar _ hT₀ hσT₀ ⟨T', hT', hσT', inter_subset_right⟩
    by_cases hyW : f x ∈ J ∪ coneSet c J'
    swap
    · exact hout _ hyW
    rcases hyW with hyJ | hyC
    · exact hZ _ (hfix₀ ⟨hyJ, x, hx₀, rfl⟩)
    obtain ⟨z, hz, t, ht, hzt⟩ := hyC
    have hG1 : ∀ y ∈ J', G y = 1 := by rw [hJ']; exact fun y hy => hy.2
    have hGy : G (f x) ≤ 1 := by
      rw [hzt, smul_add_eq_lineMap, hG.lineMap z t ht.1, hG1 z hz, mul_one]
      exact ht.2
    rcases hconeK _ hT₀ ⟨T', hT', hσT', inter_subset_right⟩ (f x) ⟨x, hx₀, rfl⟩ hGy with
      hyc | hyC'
    · exact hfixC _ (Or.inl hyc)
    rcases inter_coneSet hG (A' := f '' face (T ∩ T') ∩ {z | G z = 1}) hG1 (fun y hy => hy.2)
      ⟨⟨z, hz, t, ht, hzt⟩, hyC'⟩ with hyc | ⟨w, ⟨hwJ', hwF⟩, s, hs, hws⟩
    · exact hfixC _ (Or.inl hyc)
    · exact hfixC _ (Or.inr ⟨w, ⟨hwJ', hfix₀ ⟨hJ'J hwJ', hwF.1⟩⟩, s, hs, hws⟩)

/-! ### Weber's Lemma 6 -/

/-- **Weber's Lemma 6** ([We67, §6]). Let `f` satisfy Weber's invariant on `K`, let `σ, τ` be
faces of `K`, neither containing the other, with common face `σ ∩ τ` (the vertices of the frame
`Φ`), in Weber's range (`#σ, #τ ≤ n + 1`, `3n + 3 ≤ 2d`, `p = #σ - 1 ≥ 2`). Let `J, J', B` satisfy
a)–f) of Lemma 5 (`WeberLemma5Props`; d) for faces `Tⱼ` that include all faces disjoint from `σ`),
`f` the structure `WeberTubeForm` near `N`, and `J` the properties `WeberLemma5Extra`. Then there is
a move `Ψ` on `W = J ∪ (J' * c)` (`IsStarMove`) such that `f₂' = starMove K σ Ψ f` (`Ψ ∘ f` on the
star of `σ`, `f` elsewhere) satisfies Weber's invariant, keeps the clean pairs `(σ, Tⱼ)`, and
* 1) `f₂'(B₁ᵖ) ∩ f₂'(B₁^q) ⊆ Δ_λ = {ω = 0, G ≤ 1}`, the image of the shrunken common face
  (`B₁ᵖ = σ ∩ f⁻¹ N`, `B₁^q = τ ∩ f⁻¹ N`);
* 2) `f₂'(B₂ᵖ) ∩ f₂'(τ₂) = ∅`. -/
theorem weber_lemma6 {K : Cx N} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : WInv K f)
    {σ τ : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) (hστ : ¬ σ ⊆ τ)
    (hτσ : ¬ τ ⊆ σ) {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m₀ : ℕ}
    (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {b : Fin (N + 1) → ℝ}
    (hι : Fintype.card ι = #(σ ∩ τ)) {n : ℕ} (hσn : #σ ≤ n + 1) (hτn : #τ ≤ n + 1)
    (hdn : 3 * n + 3 ≤ 2 * d) (hp : 3 ≤ #σ) {r : ℕ} {T : Fin r → Finset (Fin (N + 1))}
    (hT : ∀ j, T j ∈ K.faces) (hTσ : ∀ j, ¬ σ ⊆ T j)
    (hfar : ∀ T' ∈ K.faces, Disjoint σ T' → ∃ j, T j = T')
    {J J' B : Set (Fin d → ℝ)} (h5 : WeberLemma5Props Φ lam δ f b σ τ T J J' B)
    (hW : WeberTubeForm K f σ τ Φ lam δ b) (hX : WeberLemma5Extra K f σ τ Φ lam δ b J J' B) :
    ∃ Ψ : (Fin d → ℝ) → Fin d → ℝ, IsStarMove K σ f Ψ (J ∪ coneSet (vcentre a) J') ∧
      WInv K (starMove K σ Ψ f) ∧
      (∀ j, Clean f σ (T j) → Clean (starMove K σ Ψ f) σ (T j)) ∧
      starMove K σ Ψ f '' (face σ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ∩
          starMove K σ Ψ f '' (face τ ∩ {x | Φ.gauge lam δ (f x) ≤ 1}) ⊆
        {y | Φ.ω y = 0 ∧ Φ.gauge lam δ y ≤ 1} ∧
      Disjoint (starMove K σ Ψ f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}))
        (starMove K σ Ψ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x))) := by
  classical
  obtain ⟨Ψ, A', P₁, hM, hA'B, hA'q, hP₁J, hP₁D⟩ :=
    exists_lemma6Move hστ hτσ Φ hlam hδ hι hσn hτn hdn hp h5 hW hX
  obtain ⟨hJG, hJ, hJ'def, hJ', hJ'bd, -, -, hd, he, hBJ', -, hBdJ', hf2, -, -⟩ := h5
  set G := Φ.gauge lam δ with hGdef
  set c := vcentre a with hcdef
  set Δ := Φ.base lam with hΔdef
  set S := Φ.link δ with hSdef
  set Λσ := f '' {x | x ∈ face σ ∧ f x ∈ S} with hΛσdef
  set Λτ := f '' {x | x ∈ face τ ∧ f x ∈ S} with hΛτdef
  set Bd := joinSet Δ B with hBddef
  set W := J ∪ coneSet c J' with hWdef
  set Z := plBoundary d J \ (Bd \ plBoundary (d - 1) Bd) with hZdef
  have hG : IsGaugeAt c G := Φ.isGaugeAt hlam hδ
  have hJ'ne : J'.Nonempty := IsPLBallE.nonempty hJ'
  have hJ'G : ∀ y ∈ J', G y = 1 := by rw [hJ'def]; exact fun y hy => hy.2
  have hJ'J : J' ⊆ J := by rw [hJ'def]; exact inter_subset_left
  have hZ : ∀ z ∈ Z, Ψ z = z := fun z hz => hM.fix z hz.1 hz.2
  have hmove := isStarMove_of_move hf hG hJ.isCompactPolyhedron' hJ'.isCompactPolyhedron'
    hJ'def hJ'ne hM.pl hM.maps hM.inj hM.out hM.cone hZ
    (fun T hT hst => hW.cone T hT (Or.inl (clean_of_star hf hst))) hX.star hX.frontier
  have hconeF : ∀ z, G z = 1 → ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ (t • z + (1 - t) • c) = t • Ψ z + (1 - t) • c := fun z hz t ht =>
    hG.move_cone hJG hJ'def hJ'ne hM.out hM.cone hz ht
  have hapex : Ψ c = c := fix_apex_of_cone hJ'ne hM.cone
  have hcσ : c ∈ f '' face σ := hW.centre
  -- the support meets the faces `Tⱼ` only in `f(σ ∩ Tⱼ)`
  have hsupp : ∀ i, Clean f σ (T i) → (c ∈ f '' face (T i) → c ∈ f '' face (σ ∩ T i)) →
      W ∩ f '' face (T i) ⊆ f '' face (σ ∩ T i) := by
    intro i hcl hci
    refine support_inter_subset hG (hJ'def ▸ inter_subset_left) hJ'G (hd i)
      (hW.cone _ (hT i) (Or.inl hcl)) ?_ hci
    by_cases hne : (σ ∩ T i).Nonempty
    · exact hW.cone_sub _ (K.down_closed σ hσK _ inter_subset_left hne)
        (Or.inl (clean_of_star hf ⟨σ, hσK, subset_rfl, inter_subset_left⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, face_empty_eq, image_empty, empty_inter]
      rintro _ ⟨_, h, -⟩
      exact h
  refine ⟨Ψ, hmove, ?_, ?_, ?_, ?_⟩
  · -- Weber's invariant
    refine winv_starMove hmove hf hσK fun T' hT' hdis => ?_
    obtain ⟨i, rfl⟩ := hfar T' hT' hdis
    have hci : c ∈ f '' face (T i) → c ∈ f '' face (σ ∩ T i) := fun hc =>
      absurd hc (Set.disjoint_left.1 (hf.2.2 σ hσK _ hT' hdis) hcσ)
    have h := hsupp i (clean_of_disjoint hf hσK hT' hdis) hci
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, face_empty_eq, image_empty] at h
    exact Set.disjoint_iff.2 h
  · -- the clean pairs
    intro i hcl
    exact clean_starMove hmove hf hσK (hT i) (hTσ i)
      (hsupp i hcl fun hc => hcl ⟨hcσ, hc⟩) hcl
  · -- 1)
    have hstarσ : face σ ⊆ starSet K σ := face_subset_starSet hσK subset_rfl
    set Λ' := A' ∪ (Λσ \ B) with hΛ'def
    have hΛ'S : Λ' ⊆ S := union_subset (hA'B.trans fun y hy => (hBJ' hy).2)
      (sdiff_subset.trans (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
    have hΛτS : Λτ ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hdis : Disjoint Λ' Λτ := by
      rw [Set.disjoint_left]
      rintro y (hyA | ⟨hyσ, hyB⟩) hyτ
      · exact Set.disjoint_left.1 hA'q hyA hyτ
      · exact hyB (hf2 ⟨hyσ, hyτ⟩).1
    -- the new image of a point of `∂N ∩ f(σ)`
    have hnew : ∀ z ∈ joinSet Δ Λσ, Ψ z ∈ joinSet Δ Λ' := by
      intro z hz
      have hzG : G z = 1 := Φ.joinSet_base_subset hlam hδ
        (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) z hz
      by_cases hzBd : z ∈ Bd
      · have hzQ : z ∈ joinSet Δ (B ∩ Λσ) := Φ.inter_joinSet_base hδ
          (fun y hy => (hBJ' hy).2) (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) ⟨hzBd, hz⟩
        have : Ψ z ∈ joinSet Δ A' := hM.image_Q ▸ mem_image_of_mem Ψ hzQ
        exact joinSet_mono_right Set.subset_union_left this
      · have hΨz : Ψ z = z := by
          by_cases hzJ' : z ∈ J'
          · exact hM.fix z (hJ'bd hzJ') fun h => hzBd h.1
          · refine hM.out z fun hzW => hzJ' ?_
            rcases hzW with hzJ | hzC
            · exact hJ'def ▸ ⟨hzJ, hzG⟩
            · obtain ⟨y, hy, t, ht, rfl⟩ := hzC
              have hGt : G (t • y + (1 - t) • c) = t := by
                rw [smul_add_eq_lineMap, hG.lineMap y t ht.1, hJ'G y hy, mul_one]
              rw [hGt] at hzG
              subst hzG
              simpa using hy
        rw [hΨz]
        by_cases h0 : Φ.ω z = 0
        · exact Or.inl (Or.inl ((Φ.mem_joinSet_base hδ (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
            hz).1 h0))
        obtain ⟨w, hw, -, hzw⟩ := (Φ.mem_joinSet_base hδ
          (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) hz).2 h0
        have hwB : w ∉ B := fun hwB => hzBd (joinSet_mono_right (by
          rintro _ rfl; exact hwB) hzw)
        exact joinSet_mono_right (by rintro _ rfl; exact Or.inr ⟨hw, hwB⟩) hzw
    have hP : starMove K σ Ψ f '' (face σ ∩ {x | G (f x) ≤ 1}) ⊆
        insert (vcentre a) (coneSet (vcentre a) (joinSet Δ Λ')) := by
      rintro _ ⟨x, ⟨hx, hxG⟩, rfl⟩
      rw [starMove_of_mem (hstarσ hx)]
      rcases hW.cone σ hσK (Or.inr inter_subset_left) (f x) ⟨x, hx, rfl⟩ hxG with
        hxc | ⟨z, ⟨hzσ, hzG⟩, t, ht, hzt⟩
      · rw [hxc, hapex]; exact Or.inl rfl
      · have hzJ : z ∈ joinSet Δ Λσ := by rw [← hW.join_σ]; exact ⟨hzσ, hzG⟩
        rw [hzt, hconeF z hzG t ht]
        exact Or.inr ⟨Ψ z, hnew z hzJ, t, ht, rfl⟩
    have hQ : starMove K σ Ψ f '' (face τ ∩ {x | G (f x) ≤ 1}) ⊆
        insert (vcentre a) (coneSet (vcentre a) (joinSet Δ Λτ)) := by
      rintro _ ⟨x, ⟨hx, hxG⟩, rfl⟩
      rw [starMove_eqOn hmove hτK hστ hx]
      rcases hW.cone τ hτK (Or.inr inter_subset_right) (f x) ⟨x, hx, rfl⟩ hxG with
        hxc | ⟨z, hz, t, ht, hzt⟩
      · exact Or.inl hxc
      · exact Or.inr ⟨z, hW.join_τ hz, t, ht, hzt⟩
    exact Φ.weber_lemma6_one hlam hδ hΛ'S hΛτS hdis hP hQ
  · -- 2)
    have hτ₂ : outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S} (fun x => G (f x)) ⊆
        face τ := fun x hx => hx.1
    have hnewB : starMove K σ Ψ f '' (face σ ∩ {x | 1 ≤ G (f x)}) ⊆
        (f '' (face σ ∩ {x | 1 ≤ G (f x)}) \ J) ∪ P₁ := by
      rintro _ ⟨x, ⟨hx, hxG⟩, rfl⟩
      rw [starMove_of_mem (face_subset_starSet hσK subset_rfl hx)]
      by_cases hxJ : f x ∈ J
      · exact Or.inr (hM.image_P ▸ mem_image_of_mem Ψ ⟨hxJ, x, ⟨hx, hxG⟩, rfl⟩)
      · left
        have hnot : f x ∉ W := by
          rintro (h | ⟨y, hy, t, ht, hyt⟩)
          · exact hxJ h
          · have hGt : G (f x) = t := by
              rw [hyt, smul_add_eq_lineMap, hG.lineMap y t ht.1, hJ'G y hy, mul_one]
            have ht1 : t = 1 := le_antisymm ht.2 (hGt ▸ hxG)
            subst ht1
            simp only [one_smul, sub_self, zero_smul, add_zero] at hyt
            exact hxJ (hyt ▸ hJ'J hy)
        rw [hM.out _ hnot]
        exact ⟨⟨x, ⟨hx, hxG⟩, rfl⟩, hxJ⟩
    have hold : starMove K σ Ψ f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S}
        (fun x => G (f x)) = f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ S}
          (fun x => G (f x)) :=
      image_congr fun x hx => starMove_eqOn hmove hτK hστ (hτ₂ hx)
    rw [hold]
    exact (weber_lemma6_two he hP₁J hP₁D).mono_left hnewB

end TopComb.HW
