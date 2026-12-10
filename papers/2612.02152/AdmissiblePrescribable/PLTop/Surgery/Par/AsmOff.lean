module

public import AdmissiblePrescribable.PLTop.Surgery.SAsmHyp
public import AdmissiblePrescribable.PLTop.Surgery.SClause1
public import AdmissiblePrescribable.PLTop.Surgery.SBoxPL
public import AdmissiblePrescribable.PLTop.Surgery.SPrePL

@[expose] public section

/-!
# Assembly: clause 3♭ off `P` (C1♭)

`K_O = Ψ(body ρ')`: compact, inside `int I^p ∩ {h ∘ F < 0}`; `b_F ⊆ Pset ρ' ∪ K_O`; and
`F'(K_O)` misses `G(b_G)` (`body_off_G`, `Par/S5Setup.lean`, with `F' ∘ Ψ = Q` on the box).
-/

noncomputable section

open Set Metric

namespace AdmissiblePrescribable.SBox

namespace Setup

variable {k nN q d p : ℕ} (S : Setup k nN q d p)

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

theorem isCompact_box (tlo thi : ℝ) : IsCompact (Data.box (k := k) (nN := nN) tlo thi) := by
  have : Data.box (k := k) (nN := nN) tlo thi =
      Icc tlo thi ×ˢ (closedBall (0 : Fin k → ℝ) 1 ×ˢ closedBall (0 : Fin nN → ℝ) 1) := by
    ext x; simp [Data.box]
  rw [this]
  exact isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem isCompact_body (hτ : Continuous S.D.τ) (ρ' : ℝ) : IsCompact (S.body ρ') := by
  have hb := isCompact_box (k := k) (nN := nN) S.tlo S.thi
  have hc : IsClosed (S.body ρ') := by
    have h1 : IsClosed {x : X3 | x.1 ∈ Icc S.D.μ (1 - S.D.μ) ∧
        (ρ' ≤ ‖x.2.2‖ ∨ S.D.τ x.2.1 ≤ S.D.μ / 2)} :=
      (isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))).union
          (isClosed_le (hτ.comp (continuous_fst.comp continuous_snd)) continuous_const))
    have h2 : IsClosed {x : X3 | (x.1 ≤ S.D.μ ∨ 1 - S.D.μ ≤ x.1) ∧ ρ' ≤ ‖x.2.2‖} :=
      ((isClosed_le continuous_fst continuous_const).union
        (isClosed_le continuous_const continuous_fst)).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd)))
    have e : S.body ρ' = (Data.box S.tlo S.thi ∩ {x : X3 | x.1 ∈ Icc S.D.μ (1 - S.D.μ) ∧
        (ρ' ≤ ‖x.2.2‖ ∨ S.D.τ x.2.1 ≤ S.D.μ / 2)}) ∪ (Data.box S.tlo S.thi ∩
        {x : X3 | (x.1 ≤ S.D.μ ∨ 1 - S.D.μ ≤ x.1) ∧ ρ' ≤ ‖x.2.2‖}) := rfl
    rw [e]
    exact (hb.isClosed.inter h1).union (hb.isClosed.inter h2)
  exact hb.of_isClosed_subset hc fun x hx => by
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1

theorem continuous_Ψ : Continuous S.Ψ := by
  simpa using S.hΨpl.continuousOn

/-- **Clause 3♭ off `P`, without polyhedrality**: `K_O = Ψ(body ρ')`. -/
theorem off_parts (hτ : Continuous S.D.τ) {Lo Ly δ : ℝ} (hA : S.S5Extra Lo Ly δ) {ρ' : ℝ}
    (hρ' : 0 < ρ') :
    S.Pset ρ' ⊆ S.bF ∧ ∃ KO : Set (Fin p → ℝ), IsCompact KO ∧
      KO ⊆ {u | u ∈ interior (unitCube p) ∧ S.h (S.F u) < 0} ∧
      (∀ u ∈ unitCube p, S.h (S.F u) ≤ 0 → u ∈ S.Pset ρ' ∨ u ∈ KO) ∧
      Disjoint (S.F' '' KO) (S.G '' S.bG) := by
  have hbody : S.body ρ' ⊆ Data.box S.tlo S.thi := fun x hx => by
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1
  refine ⟨inter_subset_left, S.Ψ '' S.body ρ', (S.isCompact_body hτ ρ').image S.continuous_Ψ,
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact S.hΨbox x (hbody hx)
  · intro u hu hhu
    by_cases hbox : S.Ψinv u ∈ Data.box S.tlo S.thi
    · set x := S.Ψinv u
      have hux : S.Ψ x = u := S.hΨΨinv u
      obtain ⟨⟨ht1, ht2⟩, hm, hz⟩ := hbox
      by_cases hmid : x.1 ∈ Icc S.D.μ (1 - S.D.μ)
      · by_cases hsat : ‖x.2.2‖ ≤ ρ' ∧ S.D.μ / 2 ≤ S.D.τ x.2.1
        · exact Or.inl ⟨⟨hu, hhu⟩, Or.inl ⟨x, Or.inl ⟨⟨⟨ht1, ht2⟩, hm, hz⟩, hmid, hsat.1, hsat.2⟩,
            hux⟩⟩
        · refine Or.inr ⟨x, Or.inl ⟨⟨⟨ht1, ht2⟩, hm, hz⟩, hmid, ?_⟩, hux⟩
          rw [not_and_or, not_le, not_le] at hsat
          rcases hsat with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
      · have hleg : x.1 ≤ S.D.μ ∨ 1 - S.D.μ ≤ x.1 := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hmid
          rcases hmid with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        by_cases hz' : ‖x.2.2‖ ≤ ρ'
        · exact Or.inl ⟨⟨hu, hhu⟩, Or.inl ⟨x, Or.inr ⟨⟨⟨ht1, ht2⟩, hm, hz⟩, hleg, Or.inl hz'⟩,
            hux⟩⟩
        · exact Or.inr ⟨x, Or.inr ⟨⟨⟨ht1, ht2⟩, hm, hz⟩, hleg, (not_le.1 hz').le⟩, hux⟩
    · refine Or.inl ⟨⟨hu, hhu⟩, Or.inr ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hbox (by rw [S.hΨinvΨ]; exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨v, hv, hvx⟩
    have e := F'_Ψ (S := S) (hbody hx)
    exact body_off_G hA hρ' x hx v hv (hvx.trans e)

/-! ### Polyhedrality of `P` (the complement of the *open* box) -/

section poly

open SBox (pl_t pl_m pl_z pl_ρ)

local notation "PLX" f => TauCeti.IsPiecewiseAffineOn f (univ : Set X3)

theorem poly_le {f : X3 → ℝ} (hf : PLX f) (c : ℝ) : IsPolyhedron {x : X3 | f x ≤ c} := by
  simpa using isPolyhedron_univ.inter_sublevel hf c

theorem poly_ge {f : X3 → ℝ} (hf : PLX f) (c : ℝ) : IsPolyhedron {x : X3 | c ≤ f x} := by
  simpa using isPolyhedron_univ.inter_superlevel hf c

theorem pl_normM : PLX (fun x : X3 => ‖x.2.1‖) := (isPL_norm k).comp pl_m (mapsTo_univ _ _)

theorem poly_box (tlo thi : ℝ) : IsPolyhedron (Data.box (k := k) (nN := nN) tlo thi) := by
  have e : Data.box (k := k) (nN := nN) tlo thi = {x : X3 | tlo ≤ x.1} ∩ {x : X3 | x.1 ≤ thi} ∩
      {x : X3 | ‖x.2.1‖ ≤ 1} ∩ {x : X3 | ‖x.2.2‖ ≤ 1} := by
    ext x; simp [Data.box, and_assoc]
  rw [e]
  exact (((poly_ge pl_t _).inter (poly_le pl_t _)).inter (poly_le pl_normM _)).inter
    (poly_le pl_ρ _)

theorem poly_boxO_compl : IsPolyhedron S.boxOᶜ := by
  have e : S.boxOᶜ = {x : X3 | x.1 ≤ S.tlo} ∪ {x : X3 | S.thi ≤ x.1} ∪
      {x : X3 | 1 ≤ ‖x.2.1‖} ∪ {x : X3 | 1 ≤ ‖x.2.2‖} := by
    ext x
    simp only [boxO, mem_compl_iff, mem_ofPred_eq, mem_Ioo, mem_union, not_and_or, not_lt]
    tauto
  rw [e]
  exact (((poly_le pl_t _).union (poly_ge pl_t _)).union (poly_ge pl_normM _)).union
    (poly_ge pl_ρ _)

theorem isPolyhedron_bF : IsPolyhedron S.bF := by
  have hP : IsPolyhedron (unitCube p) := by
    refine isPolyhedron_of_isConvexPolyhedron ?_
    rw [unitCube, ← pi_univ_Icc]
    exact TauCeti.isConvexPolyhedron_pi_Icc 0 1
  have hhF : TauCeti.IsPiecewiseAffineOn (fun u => S.h (S.F u)) (unitCube p) :=
    S.hhpl.comp S.hFpl (mapsTo_univ _ _)
  exact hP.inter_sublevel hhF 0

/-- **`P` is a polyhedron**, when `τ` is PL. -/
theorem isPolyhedron_Pset (hτ : PLX (fun x : X3 => S.D.τ x.2.1)) (ρ' : ℝ) :
    IsPolyhedron (S.Pset ρ') := by
  have hdep : PLX (fun x : X3 => S.D.dep x.1) :=
    pl_t.min ((TauCeti.isPiecewiseAffineOn_const _ _).min
      ((TauCeti.isPiecewiseAffineOn_const 1 _).sub pl_t))
  have hz0 : PLX (fun x : X3 => S.D.z0 x.1 x.2.1 ‖x.2.2‖ + S.D.dep x.1) := by
    have hinner : PLX (fun x : X3 => max 0 (min (S.D.τ x.2.1 - S.D.cc * max 0 (‖x.2.2‖ - S.D.ρ₁))
        (min (S.D.κ' * max 0 (x.1 + 2 * S.D.a)) (S.D.κ' * max 0 (1 + 2 * S.D.a - x.1))))) :=
      (TauCeti.isPiecewiseAffineOn_const 0 _).max
        ((hτ.sub (Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          (pl_ρ.sub (TauCeti.isPiecewiseAffineOn_const S.D.ρ₁ _))) S.D.cc)).min
        ((Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          (pl_t.add (TauCeti.isPiecewiseAffineOn_const (2 * S.D.a) _))) S.D.κ').min
         (Box.pl_const_mul ((TauCeti.isPiecewiseAffineOn_const 0 _).max
          ((TauCeti.isPiecewiseAffineOn_const (1 + 2 * S.D.a) _).sub pl_t)) S.D.κ'))) |>.congr
            fun x _ => by simp
    exact (Box.pl_const_mul hinner S.D.lam).congr fun x _ => by simp [Data.z0]
  have hsat : IsPolyhedron (S.satM ρ') := by
    have e : S.satM ρ' = Data.box S.tlo S.thi ∩ {x : X3 | S.D.μ ≤ x.1} ∩
        {x : X3 | x.1 ≤ 1 - S.D.μ} ∩ {x : X3 | ‖x.2.2‖ ≤ ρ'} ∩ {x : X3 | S.D.μ / 2 ≤ S.D.τ x.2.1} := by
      ext x
      simp only [satM, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      tauto
    rw [e]
    exact ((((poly_box _ _).inter (poly_ge pl_t _)).inter (poly_le pl_t _)).inter
      (poly_le pl_ρ _)).inter (poly_ge hτ _)
  have hleg : IsPolyhedron (S.legsP ρ') := by
    have e : S.legsP ρ' = Data.box S.tlo S.thi ∩ ({x : X3 | x.1 ≤ S.D.μ} ∪ {x : X3 | 1 - S.D.μ ≤ x.1}) ∩
        ({x : X3 | ‖x.2.2‖ ≤ ρ'} ∪ ({x : X3 | S.D.z0 x.1 x.2.1 ‖x.2.2‖ + S.D.dep x.1 ≤ 0} ∩
          {x : X3 | 0 ≤ S.D.z0 x.1 x.2.1 ‖x.2.2‖ + S.D.dep x.1})) := by
      ext x
      simp only [legsP, mem_ofPred_eq, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨h1, h2, h3 | h3⟩
        · exact ⟨⟨h1, h2⟩, Or.inl h3⟩
        · exact ⟨⟨h1, h2⟩, Or.inr ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3 | ⟨h3, h4⟩⟩
        · exact ⟨h1, h2, Or.inl h3⟩
        · exact ⟨h1, h2, Or.inr (by linarith)⟩
    rw [e]
    exact ((poly_box _ _).inter ((poly_le pl_t _).union (poly_ge pl_t _))).inter
      ((poly_le pl_ρ _).union ((poly_le hz0 _).inter (poly_ge hz0 _)))
  have hT := (hsat.union hleg).union S.poly_boxO_compl
  have e : S.Pset ρ' = S.bF ∩ S.Ψinv ⁻¹' (S.satM ρ' ∪ S.legsP ρ' ∪ S.boxOᶜ) := by
    ext u
    have himg : ∀ T : Set X3, u ∈ S.Ψ '' T ↔ S.Ψinv u ∈ T := fun T =>
      ⟨fun ⟨x, hx, hxu⟩ => by rw [← hxu, S.hΨinvΨ]; exact hx,
        fun h => ⟨_, h, S.hΨΨinv u⟩⟩
    simp only [Pset, mem_inter_iff, mem_union, mem_compl_iff, mem_preimage, himg]
  rw [e]
  exact S.isPolyhedron_bF.inter_preimage (S.hΨinvpl.mono fun u hu => hu.1) hT

end poly

end Setup

namespace Pre

variable {k nN q d p : ℕ}

local notation "X3" => ℝ × (Fin k → ℝ) × (Fin nN → ℝ)

theorem pl_τ_setup (P : Pre k nN q d p) (A : Params k q d) (hA : Params.Ok P A) :
    TauCeti.IsPiecewiseAffineOn (fun x : X3 => (P.setup A hA).D.τ x.2.1) univ :=
  (isPL_τfun _ _ _ _).comp SBox.pl_m (mapsTo_univ _ _)

/-- **Clause 3♭ off `P`**: `P` is a polyhedron in `b_F`, and `K_O = Ψ(body)` (`body_off_G`). -/
theorem late_off {H : ConeHyp d p q k} {P : Pre k nN q d p} (_hP : P.Fits H)
    {c' : Fin d → ℝ} {δ : ℝ} (_hc : P.ApexOK H c' δ) :
    P.Late c' (fun A hA => P.S5Any A hA →
      IsPolyhedron ((P.setup A hA).Pset (1 / 8)) ∧ (P.setup A hA).Pset (1 / 8) ⊆ (P.setup A hA).bF ∧
      ∃ KO : Set (Fin p → ℝ), IsCompact KO ∧
        KO ⊆ {u | u ∈ interior (unitCube p) ∧ P.h (P.F u) < 0} ∧
        (∀ u ∈ unitCube p, P.h (P.F u) ≤ 0 → u ∈ (P.setup A hA).Pset (1 / 8) ∨ u ∈ KO) ∧
        Disjoint ((P.setup A hA).F' '' KO) ((P.setup A hA).G '' (P.setup A hA).bG)) := by
  refine ⟨1, one_pos, fun ε₁ _ R rτ _ => ⟨1, one_pos, fun A hA _ _ _ _ _ _ hS5 => ?_⟩⟩
  obtain ⟨Lo, Ly, δ', h5⟩ := hS5
  set S := P.setup A hA
  have hτ := P.pl_τ_setup A hA
  have hτc : Continuous S.D.τ := by
    have : TauCeti.IsPiecewiseAffineOn S.D.τ univ := isPL_τfun _ _ _ _
    simpa using this.continuousOn
  obtain ⟨-, KO, hK, hKs, hcov, hdis⟩ := S.off_parts hτc h5 (by norm_num : (0 : ℝ) < 1 / 8)
  exact ⟨S.isPolyhedron_Pset hτ _, inter_subset_left, KO, hK, hKs, hcov, hdis⟩

end Pre

end AdmissiblePrescribable.SBox
