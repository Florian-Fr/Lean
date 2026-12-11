module

public import TopComb.Homotopy.SlabGlue
public import TopComb.Homotopy.Agree
public import TopComb.Homotopy.Sphere

@[expose] public section

/-!
# From free homotopy to homotopy relative to a face

`TopComb.Slab.relUpgradeStmt` proves `TopComb.Slab.RelUpgradeStmt`: for a simply connected `Z`, two
maps on the slab boundary `Bd k` that agree on the bottom face `M` and are freely homotopic are
homotopic relative to `M`. With `TopComb.Slab.extends_glue_of_homotopic` this turns the free
homotopies delivered by Freudenthal and Pontryagin–Thom into the gluing statement of the `r = 2`
local realization.

## Proof

* `TopComb.Slab.hasHomotopyExtensionProperty_bot`: the bottom face has the homotopy extension
  property in `Bd k`. It has it in bottom ∪ sides (closed pasting; `{0} × ∂P` in `I × ∂P` by Strøm
  and the retraction of `I × I` onto `{0} × I ∪ I × {0}`), and bottom ∪ sides has it in `Bd k`
  (`TopComb.Slab.hasHomotopyExtensionProperty_DnB`); cofibrations compose
  (TauCeti's `HasHomotopyExtensionProperty.image_of_isEmbedding`).
* `TopComb.exists_loop_nullhomotopy` (**loop lemma**): a loop of maps `β : I × Q → Z` from `μ` to
  `μ`, with `Q` contractible and `Z` simply connected, is homotopic to the constant loop relative
  to its ends. The boundary data on `∂(I × I) × Q` is deformed, by contracting `Q`, to data
  independent of `Q`; that is a loop `∂(I × I) → Z`, null since `π₁(Z) = 1`, so it extends over the
  square, and extendability is a homotopy invariant (HEP of `∂(I × I) × Q`, Strøm).
* The restriction to `M` of a free homotopy is such a loop; the loop lemma and
  `TopComb.AgreeAlong.of_homotopicRel` give the homotopy rel `M`.
-/

noncomputable section

namespace TopComb

open Set Metric ContinuousMap TauCeti
open scoped unitInterval

/-! ### `{0}` has the HEP in `I` -/

/-- The retraction of `I × I` onto `{0} × I ∪ I × {0}`:
`(s, t) ↦ (max (s − t) 0, max (t − s) 0)`. -/
def lRetraction : C(I × I, I × I) where
  toFun p := (⟨max ((p.1 : ℝ) - p.2) 0, le_max_right _ _,
      max_le (by linarith [p.1.2.2, p.2.2.1]) zero_le_one⟩,
    ⟨max ((p.2 : ℝ) - p.1) 0, le_max_right _ _, max_le (by linarith [p.2.2.2, p.1.2.1]) zero_le_one⟩)
  continuous_toFun := by fun_prop

/-- `{0}` has the homotopy extension property in `I`. -/
theorem hasHomotopyExtensionProperty_zero : HasHomotopyExtensionProperty ({0} : Set I) := by
  refine hasHomotopyExtensionProperty_of_retraction isClosed_singleton (r := lRetraction)
    (fun p => ?_) (fun p hp => ?_)
  · rw [mem_cylinderExtensionDomain_iff, mem_singleton_iff]
    rcases le_total (p.1 : ℝ) p.2 with h | h
    · left
      exact Subtype.ext (by simp [lRetraction, h])
    · right
      exact Subtype.ext (by simp [lRetraction, h])
  · rw [mem_cylinderExtensionDomain_iff, mem_singleton_iff] at hp
    obtain ⟨s, t⟩ := p
    rcases hp with h | h
    · simp only at h
      subst h
      ext <;> simp [lRetraction, t.2.1]
    · simp only at h
      subst h
      ext <;> simp [lRetraction, s.2.1]

/-! ### The loop lemma -/

/-- The boundary of the square `I × I`. -/
def sqBd : Set (I × I) := ({0, 1} : Set I) ×ˢ (univ : Set I) ∪ (univ : Set I) ×ˢ ({0, 1} : Set I)

theorem isClosed_sqBd : IsClosed sqBd :=
  ((toFinite _).isClosed.prod isClosed_univ).union (isClosed_univ.prod (toFinite _).isClosed)

theorem hasHomotopyExtensionProperty_sqBd : HasHomotopyExtensionProperty sqBd :=
  hasHomotopyExtensionProperty_zero_one.prod_univ_union_univ_prod (toFinite _).isClosed
    hasHomotopyExtensionProperty_zero_one (toFinite _).isClosed

theorem abs_le_of_mem_closedBall {q : ℝ × ℝ} (hq : q ∈ closedBall (0 : ℝ × ℝ) 1) :
    |q.1| ≤ 1 ∧ |q.2| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  exact ⟨(le_max_left _ _).trans hq, (le_max_right _ _).trans hq⟩

/-- The square `I × I` is the sup-norm unit ball of `ℝ × ℝ`, its boundary the unit sphere. -/
def sqHomeomorph : I × I ≃ₜ closedBall (0 : ℝ × ℝ) 1 where
  toFun p := ⟨(2 * (p.1 : ℝ) - 1, 2 * (p.2 : ℝ) - 1), by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
      (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)⟩
  invFun q := (⟨((q : ℝ × ℝ).1 + 1) / 2, by
      have := abs_le.1 (abs_le_of_mem_closedBall q.2).1
      constructor <;> linarith [this.1, this.2]⟩,
    ⟨((q : ℝ × ℝ).2 + 1) / 2, by
      have := abs_le.1 (abs_le_of_mem_closedBall q.2).2
      constructor <;> linarith [this.1, this.2]⟩)
  left_inv p := by
    ext
    · change (2 * (p.1 : ℝ) - 1 + 1) / 2 = p.1
      ring
    · change (2 * (p.2 : ℝ) - 1 + 1) / 2 = p.2
      ring
  right_inv q := by
    ext
    · change 2 * (((q : ℝ × ℝ).1 + 1) / 2) - 1 = (q : ℝ × ℝ).1
      ring
    · change 2 * (((q : ℝ × ℝ).2 + 1) / 2) - 1 = (q : ℝ × ℝ).2
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem sqHomeomorph_mem_sphere_iff (p : I × I) :
    ((sqHomeomorph p : closedBall (0 : ℝ × ℝ) 1) : ℝ × ℝ) ∈ sphere (0 : ℝ × ℝ) 1 ↔ p ∈ sqBd := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := p
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |2 * s - 1| |2 * t - 1| = 1 ↔ _
  simp only [sqBd, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_univ, and_true,
    true_and]
  have e0 : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (|2 * x - 1| = 1 ↔ x = 0 ∨ x = 1) := fun x hx => by
    rw [abs_eq zero_le_one]
    constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  have l0 : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → |2 * x - 1| ≤ 1 := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs' := e0 s hs
  have ht' := e0 t ht
  have h0 : (⟨s, hs⟩ : I) = 0 ↔ s = 0 := Subtype.ext_iff
  have h1 : (⟨s, hs⟩ : I) = 1 ↔ s = 1 := Subtype.ext_iff
  have h0' : (⟨t, ht⟩ : I) = 0 ↔ t = 0 := Subtype.ext_iff
  have h1' : (⟨t, ht⟩ : I) = 1 ↔ t = 1 := Subtype.ext_iff
  rw [h0, h1, h0', h1']
  constructor
  · intro h
    rcases max_choice |2 * s - 1| |2 * t - 1| with hm | hm <;> rw [hm] at h
    · exact Or.inl (hs'.1 h)
    · exact Or.inr (ht'.1 h)
  · rintro (h | h)
    · rw [hs'.2 h]
      exact max_eq_left (l0 t ht)
    · rw [ht'.2 h]
      exact max_eq_right (l0 s hs)

variable {Q Z : Type*} [TopologicalSpace Q] [TopologicalSpace Z]

/-- A map on `∂(I × I)` into a simply connected space extends over the square. -/
theorem exists_extension_sqBd [SimplyConnectedSpace Z] (g : C(sqBd, Z)) :
    ∃ G : C(I × I, Z), ∀ x : sqBd, G x = g x := by
  -- transport to the unit sphere of `ℝ × ℝ`
  let e : sphere (0 : ℝ × ℝ) 1 → sqBd := fun y =>
    ⟨sqHomeomorph.symm ⟨y, sphere_subset_closedBall y.2⟩, by
      rw [← sqHomeomorph_mem_sphere_iff, Homeomorph.apply_symm_apply]
      exact y.2⟩
  let g' : C(sphere (0 : ℝ × ℝ) 1, Z) := g.comp ⟨e, by fun_prop⟩
  have hπ : ∀ z : Z, Subsingleton (HomotopyGroup (Fin 1) Z z) := fun z =>
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Z) (x := z)).subsingleton
  have hnull : g'.Nullhomotopic :=
    nullhomotopic_of_subsingleton_homotopyGroup (n := 1) (by simp) g' hπ
  obtain ⟨G', hG'⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g').1 hnull
  refine ⟨G'.comp ⟨sqHomeomorph, sqHomeomorph.continuous⟩, fun x => ?_⟩
  have hx : ((sqHomeomorph x : closedBall (0 : ℝ × ℝ) 1) : ℝ × ℝ) ∈ sphere (0 : ℝ × ℝ) 1 :=
    (sqHomeomorph_mem_sphere_iff x).2 x.2
  have := hG' ⟨_, hx⟩
  change G' (sqHomeomorph x) = g x
  rw [this]
  change g (e ⟨_, hx⟩) = g x
  congr 1
  apply Subtype.ext
  change sqHomeomorph.symm (sqHomeomorph x) = x
  exact sqHomeomorph.symm_apply_apply x

/-- **Loop lemma.** Let `Q` be contractible to `q₀` through `c`, `Z` simply connected, and
`β : I × Q → Z` a loop of maps from `μ` to `μ`. Then `β` is homotopic to the constant loop at
`μ`, relative to the ends `{0, 1} × Q`. -/
theorem exists_loop_nullhomotopy [SimplyConnectedSpace Z] (c : C(I × Q, Q))
    (hc0 : ∀ q, c (0, q) = q) (q₀ : Q) (hc1 : ∀ q, c (1, q) = q₀) (μ : C(Q, Z))
    (β : C(I × Q, Z)) (hβ0 : ∀ q, β (0, q) = μ q) (hβ1 : ∀ q, β (1, q) = μ q) :
    ∃ K : C(I × (I × Q), Z), (∀ p, K (0, p) = β p) ∧ (∀ p, K (1, p) = μ p.2) ∧
      ∀ s q, K (s, (0, q)) = μ q ∧ K (s, (1, q)) = μ q := by
  classical
  -- the boundary data on `S = ∂(I × I) × Q`, coordinates `((s, t), q)`
  let S : Set ((I × I) × Q) := sqBd ×ˢ (univ : Set Q)
  have hS : IsClosed S := isClosed_sqBd.prod isClosed_univ
  have hSH : HasHomotopyExtensionProperty S := by
    convert hasHomotopyExtensionProperty_sqBd.prod_univ_union_univ_prod isClosed_sqBd
      (hasHomotopyExtensionProperty_empty (X := Q)) isClosed_empty using 1
    simp [S]
  let bF : (I × I) × Q → Z := fun x => if x.1.1 = 0 then β (x.1.2, x.2) else μ x.2
  have hbF : ContinuousOn bF S := by
    have hc1 : ContinuousOn bF {x | x.1.1 = 0} :=
      (β.continuous.comp (show Continuous fun x : (I × I) × Q => (x.1.2, x.2) by fun_prop)).continuousOn.congr
        fun x hx => by simp [bF, show x.1.1 = 0 from hx]
    have hc2 : ContinuousOn bF (S ∩ {x | x.1.1 = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1}) :=
      (μ.continuous.comp continuous_snd).continuousOn.congr fun x hx => by
        simp only [bF, Function.comp_apply]
        split_ifs with h0
        · rcases hx.2 with h1 | h1 | h1
          · rw [h0] at h1
            exact absurd h1 zero_ne_one
          · rw [h1, hβ0]
          · rw [h1, hβ1]
        · rfl
    have hcov : S = {x : (I × I) × Q | x.1.1 = 0} ∩ S ∪
        (S ∩ {x | x.1.1 = 1 ∨ x.1.2 = 0 ∨ x.1.2 = 1}) := by
      ext x
      simp only [S, sqBd, mem_union, mem_inter_iff, mem_prod, mem_insert_iff, mem_singleton_iff,
        mem_univ, and_true, true_and, Set.mem_ofPred_eq]
      tauto
    rw [hcov]
    have c11 : Continuous fun x : (I × I) × Q => x.1.1 := by fun_prop
    have c12 : Continuous fun x : (I × I) × Q => x.1.2 := by fun_prop
    exact (hc1.mono inter_subset_left).union_of_isClosed hc2
      ((isClosed_eq c11 continuous_const).inter hS)
      (hS.inter ((isClosed_eq c11 continuous_const).union
        ((isClosed_eq c12 continuous_const).union (isClosed_eq c12 continuous_const))))
  let b : C(S, Z) := ⟨fun x => bF x, (continuousOn_iff_continuous_domRestrict.1 hbF)⟩
  -- contract `Q`: a homotopy from `b` to data independent of `Q`
  let Hc : C(I × S, Z) := ⟨fun p => bF (p.2.1.1, c (p.1, p.2.1.2)), by
    have : Continuous fun p : I × S => ((p.2.1.1, c (p.1, p.2.1.2)) : (I × I) × Q) := by fun_prop
    exact (hbF.comp_continuous this fun p => ⟨p.2.2.1, mem_univ _⟩)⟩
  -- the data at the end of the contraction extends
  let g : C(sqBd, Z) := ⟨fun x => bF (x.1, q₀), by
    exact hbF.comp_continuous (by fun_prop) fun x => ⟨x.2, mem_univ _⟩⟩
  obtain ⟨G, hG⟩ := exists_extension_sqBd g
  -- extend the reversed contraction homotopy, starting from the extension of the end data
  obtain ⟨F, hF0, hF⟩ := hSH.exists_extension_of_isClosed hS (G.comp ContinuousMap.fst)
    ⟨fun p => Hc (σ p.1, p.2), by fun_prop⟩ (fun x => by
      change bF (x.1.1, c (σ 0, x.1.2)) = G x.1.1
      rw [unitInterval.symm_zero, hc1]
      exact (hG ⟨x.1.1, x.2.1⟩).symm)
  have hFS : ∀ x : S, F (1, x) = bF x := fun x => by
    rw [hF 1 x]
    change bF (x.1.1, c (σ 1, x.1.2)) = bF x
    rw [unitInterval.symm_one, hc0]
  refine ⟨⟨fun p => F (1, ((p.1, p.2.1), p.2.2)), by fun_prop⟩, fun p => ?_, fun p => ?_,
    fun s q => ⟨?_, ?_⟩⟩
  · exact (hFS ⟨((0, p.1), p.2), Or.inl ⟨by simp, mem_univ _⟩, mem_univ _⟩).trans (by simp [bF])
  · exact (hFS ⟨((1, p.1), p.2), Or.inl ⟨by simp, mem_univ _⟩, mem_univ _⟩).trans (by simp [bF])
  · refine (hFS ⟨((s, 0), q), Or.inr ⟨mem_univ _, by simp⟩, mem_univ _⟩).trans ?_
    change (if s = 0 then β ((0 : I), q) else μ q) = μ q
    split_ifs with h
    · exact hβ0 q
    · rfl
  · refine (hFS ⟨((s, 1), q), Or.inr ⟨mem_univ _, by simp⟩, mem_univ _⟩).trans ?_
    change (if s = 0 then β ((1 : I), q) else μ q) = μ q
    split_ifs with h
    · exact hβ1 q
    · rfl

/-! ### The bottom face has the HEP in the slab boundary -/

namespace Slab

variable {k : ℕ}

/-- The bottom face of the slab boundary. -/
abbrev Bot : Set (Bd k) := {p | p.1.1 = 0}

/-- The bottom face has the HEP inside bottom ∪ sides: closed pasting with the sides `I × ∂P`,
where `{0} × ∂P` has the HEP (Strøm). -/
theorem hasHomotopyExtensionProperty_bot_Dn :
    HasHomotopyExtensionProperty {p : Dn k | p.1.1 = 0} := by
  let A : Set (Dn k) := {p | p.1.1 = 0}
  let B : Set (Dn k) := {p | p.1.2 ∈ bdA k}
  have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
  have hB : IsClosed B := (isClosed_bdA k).preimage (by fun_prop)
  have hAB : A ∪ B = univ := by
    ext p
    simp only [mem_union, mem_univ, iff_true, A, B]
    exact p.2
  refine hasHomotopyExtensionProperty_of_isClosed_union hA hB hAB ?_
  let e : I × bdA k ≃ₜ B :=
    { toFun := fun q => ⟨⟨(q.1, q.2.1), Or.inr q.2.2⟩, q.2.2⟩
      invFun := fun p => (p.1.1.1, ⟨p.1.1.2, p.2⟩)
      left_inv := fun q => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0 := hasHomotopyExtensionProperty_zero.prod_univ_union_univ_prod isClosed_singleton
    (hasHomotopyExtensionProperty_empty (X := bdA k)) isClosed_empty
  convert h0.image e using 1
  ext p
  constructor
  · intro hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    exact Or.inl ⟨hp, mem_univ _⟩
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact h.elim

/-- **The bottom face has the homotopy extension property in the slab boundary.** -/
theorem hasHomotopyExtensionProperty_bot : HasHomotopyExtensionProperty (Bot (k := k)) := by
  let j : Dn k → Bd k := fun p => ⟨p.1, Dn_subset_Bd k p.2⟩
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.inclusion (Dn_subset_Bd k)
  have hrange : range j = DnB (k := k) := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2
    · intro hp
      exact ⟨⟨p.1, hp⟩, rfl⟩
  have h := hasHomotopyExtensionProperty_bot_Dn.image_of_isEmbedding hj
    (hrange ▸ hasHomotopyExtensionProperty_DnB)
  convert h using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p.1, Or.inl hp⟩, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact hq

/-- **`RelUpgradeStmt` holds**: for a simply connected `Z`, maps on the slab boundary that agree
on the bottom face and are freely homotopic are homotopic relative to the bottom face. -/
theorem relUpgradeStmt (k : ℕ) (Z : Type*) [TopologicalSpace Z] : RelUpgradeStmt k Z := by
  intro hZ ζ ζ' hagree ⟨H⟩
  let M : Set (Bd k) := Bot
  have hMc : IsClosed M := isClosed_eq (by fun_prop) continuous_const
  -- the restriction of `H` to the bottom face is a loop of maps
  let α : BdryHomotopy M ζ ζ' := BdryHomotopy.ofHomotopy H
  have hres : ζ.restrict M = ζ'.restrict M := by
    ext a
    exact hagree a a.2
  let α' : BdryHomotopy M ζ ζ' :=
    ⟨⟨fun p => ζ p.2, by fun_prop⟩, fun a => rfl, fun a => hagree a a.2⟩
  -- the contraction of the bottom face to its centre
  let c : C(I × M, M) :=
    ⟨fun q => ⟨⟨((0 : I), ⟨(1 - (q.1 : ℝ)) • ((q.2.1.1.2 : C k) : Fin k → ℝ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [q.1.2.2])]
      exact (mul_le_of_le_one_right (by linarith [q.1.2.2])
        (mem_closedBall_zero_iff.1 q.2.1.1.2.2)).trans (by linarith [q.1.2.1])⟩), Or.inl rfl⟩,
      rfl⟩, by fun_prop⟩
  have hc0 : ∀ q, c (0, q) = q := fun q => by
    obtain ⟨⟨⟨t, u⟩, hb⟩, ht⟩ := q
    simp only [M, Bot, Set.mem_ofPred_eq] at ht
    subst ht
    apply Subtype.ext
    apply Subtype.ext
    ext <;> simp [c]
  let q₀ : M := ⟨⟨((0 : I), ⟨0, by simp⟩), Or.inl rfl⟩, rfl⟩
  have hc1 : ∀ q, c (1, q) = q₀ := fun q => by
    apply Subtype.ext
    apply Subtype.ext
    ext <;> simp [c, q₀]
  have := hZ
  obtain ⟨K, hK0, hK1, hKe⟩ := exists_loop_nullhomotopy c hc0 q₀ hc1 (ζ.restrict M)
    α.toContinuousMap (fun q => α.apply_zero q) (fun q => (α.apply_one q).trans (by
      change ζ' q = ζ q
      exact (hagree q q.2).symm))
  have hαα' : (α.toContinuousMap).HomotopicRel α'.toContinuousMap
      {p : I × M | p.1 = 0 ∨ p.1 = 1} := by
    refine ⟨⟨⟨K, fun p => hK0 p, fun p => hK1 p⟩, fun s x hx => ?_⟩⟩
    obtain ⟨t, q⟩ := x
    rcases hx with h | h
    · simp only at h
      subst h
      change K (s, (0, q)) = α ((0 : I), q)
      rw [(hKe s q).1, α.apply_zero]
    · simp only at h
      subst h
      change K (s, (1, q)) = α ((1 : I), q)
      rw [(hKe s q).2, α.apply_one]
      exact (hagree q q.2)
  obtain ⟨G, hG⟩ := (agreeAlong_ofHomotopy H).of_homotopicRel hMc hasHomotopyExtensionProperty_bot
    (α' := α') hαα'
  exact ⟨⟨G, fun t x hx => by
    change G (t, x) = ζ x
    exact hG t ⟨x, hx⟩⟩⟩

end Slab

end TopComb
