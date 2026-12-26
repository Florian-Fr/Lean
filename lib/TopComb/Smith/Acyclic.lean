module

public import TopComb.Smith.Transfer
public import TopComb.Smith.CoefficientSequence
public import TopComb.Smith.Spheres
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Acyclic orbit spaces

Bredon, *Introduction to Compact Transformation Groups*, Section III.5 (pp. 131–132).

* `K/G'` as a regular `G/G'`-complex for a normal subgroup `G'` (`Smith.isRegularAction_quotient`;
  the action of `G/G'` on the `G'`-orbits is TauCeti's
  `MulAction.orbitRel.Quotient.instMulActionQuotientGroup`), and `K/G ≅ (K/G')/(G/G')`
  (`Smith.quotientQuotientEquiv`, `Smith.relChainComplexQuotientQuotientIso`).
* Mod `p` acyclicity (`Smith.IsModHomologyDisk p K ⊥ 0`) passes to `K/G`: for `G` of prime order
  by III.4.1, (3.4), III.5.2 and the sequence of the triple `(K*, K^G, ∅)`
  (`Smith.quotient_isModHomologyDisk_of_card_eq_prime`), for `p`-groups by induction on `|G|`
  (`Smith.quotient_isModHomologyDisk_of_isPGroup`), for finite groups through a Sylow
  `p`-subgroup and (2.6) (`Smith.quotient_isModHomologyDisk`).
* Reduced homology: `Smith.IsReducedAcyclic`, `Smith.IsAcyclic` (`H̃_i(K; R) = 0` for all `i`,
  through the augmentation `Smith.relAugmentation`), `H_0 ≅ R`
  (`Smith.homologyZeroEquivOfIsAcyclic`), and integral acyclicity implies mod `p` acyclicity
  (`Smith.isAcyclic_zmod_of_isAcyclic_int`).
* **Theorem III.5.4** (`Smith.isAcyclic_quotient`): a finite group acting regularly on a
  finite-dimensional integrally acyclic complex has an integrally acyclic orbit complex.
* Theorem III.5.5, parts: the case of a group of prime order
  (`Smith.quotient_subsingleton_homology_of_card_eq_prime`), the step from a subgroup of index
  prime to `p` (`Smith.quotient_subsingleton_homology_of_subgroup`) and the integral clause
  (`Smith.quotient_subsingleton_homology_int`).
-/

noncomputable section

open Finset Finsupp CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Tower

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] (H : Subgroup G) [H.Normal]

omit [H.Normal] in
theorem orbitQuotMk_eq_iff {v w : ι} :
    orbitQuotMk H v = orbitQuotMk H w ↔ ∃ h : H, h • w = v :=
  Quotient.eq''

/-- The `G/H`-action on `H`-orbits on representatives. -/
theorem quotientGroup_smul_orbitQuotMk (g : G) (v : ι) :
    (g : G ⧸ H) • orbitQuotMk H v = orbitQuotMk H (g • v) :=
  rfl

/-- Every element of `G/H` acts as a representative. -/
theorem smul_orbitQuotMk (q : G ⧸ H) (v : ι) :
    q • orbitQuotMk H v = orbitQuotMk H (q.out • v) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  rfl

variable {K : AbstractSimplicialComplex ι}

/-- `G/H` acts simplicially on `K/H`. -/
instance isSimplicialAction_quotient [DecidableEq (MulAction.orbitRel.Quotient H ι)]
    [K.IsSimplicialAction G] : (K.quotient H).IsSimplicialAction (G ⧸ H) where
  smul_mem q s hs := by
    classical
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
    refine mem_quotient_iff_image.mpr ⟨σ.image (q.out • ·),
      IsSimplicialAction.image_smul_mem q.out hσ, ?_⟩
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    congr 1
    funext v
    exact (smul_orbitQuotMk H q v).symm

/-- **`K/G'` is a regular `G/G'`-complex** (Bredon, p. 131): condition (B) for a subgroup
`H̄ ≤ G/G'` follows from (B) for its preimage in `G`. -/
instance isRegularAction_quotient [DecidableEq (MulAction.orbitRel.Quotient H ι)]
    [IsRegularAction K G] : IsRegularAction (K.quotient H) (G ⧸ H) where
  conditionB Hb := by
    classical
    let Hp : Subgroup G := Hb.comap (QuotientGroup.mk' H)
    have hHp : ∀ h : G, h ∈ H → h ∈ Hp := fun h hh => by
      change (QuotientGroup.mk' H) h ∈ Hb
      have h1 : (QuotientGroup.mk' H) h = 1 := (QuotientGroup.eq_one_iff h).mpr hh
      rw [h1]
      exact Hb.one_mem
    intro s hs t ht f hf
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs
    obtain ⟨τ, hτ, rfl⟩ := mem_quotient_iff_image.mp ht
    have hout : ∀ v, ((f (orbitQuotMk H v) : G ⧸ H).out : G) ∈ Hp := fun v => by
      change (QuotientGroup.mk' H) (f (orbitQuotMk H v) : G ⧸ H).out ∈ Hb
      rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq']
      exact (f _).2
    -- for `v ∈ σ`, an element of `H` moving `f(v*).out • v` into `τ`
    have hlift : ∀ v ∈ σ, ∃ h : H, ∃ w ∈ τ,
        (h : G) • (f (orbitQuotMk H v) : G ⧸ H).out • v = w := by
      intro v hv
      have := hf (orbitQuotMk H v) (Finset.mem_image_of_mem _ hv)
      rw [smul_orbitQuotMk] at this
      obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp this
      obtain ⟨h, hh⟩ := (orbitQuotMk_eq_iff H).mp hwv
      exact ⟨h, w, hw, hh⟩
    let F : ι → Hp := fun v => if hv : v ∈ σ then
      ⟨((hlift v hv).choose : G) * (f (orbitQuotMk H v) : G ⧸ H).out,
        Hp.mul_mem (hHp _ (hlift v hv).choose.2) (hout v)⟩ else 1
    have hF : ∀ v ∈ σ, (F v : G) • v ∈ τ := fun v hv => by
      obtain ⟨w, hw, hwv⟩ := (hlift v hv).choose_spec
      simp only [F, hv, dite_true, mul_smul]
      rw [hwv]
      exact hw
    obtain ⟨⟨h, hh⟩, hhs⟩ := IsRegularAction.conditionB (K := K) Hp hσ hτ F hF
    refine ⟨⟨(h : G ⧸ H), hh⟩, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have := hhs v hv
    simp only [F, hv, dite_true, mul_smul] at this
    change (h : G ⧸ H) • orbitQuotMk H v = _
    rw [quotientGroup_smul_orbitQuotMk, this, smul_orbitQuotMk]
    exact (orbitQuotMk_eq_iff H).mpr ⟨(hlift v hv).choose, rfl⟩

variable (ι) in
/-- **`(K/G')/(G/G')` has the vertices of `K/G`**: the `G/G'`-orbits of `G'`-orbits are the
`G`-orbits. -/
def quotientQuotientEquiv :
    MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H ι) ≃
      MulAction.orbitRel.Quotient G ι where
  toFun := Quotient.lift
    (Quotient.lift (fun v => orbitQuotMk G v) fun v w ⟨h, hh⟩ =>
      Quotient.sound (show MulAction.orbitRel G ι v w from ⟨(h : G), hh⟩))
    (by
      rintro a b ⟨q, rfl⟩
      induction b using Quotient.inductionOn' with
      | h v =>
        dsimp only
        rw [show q • (Quotient.mk'' v : MulAction.orbitRel.Quotient H ι) =
          orbitQuotMk H (q.out • v) from smul_orbitQuotMk H q v]
        exact Quotient.sound (show MulAction.orbitRel G ι (q.out • v) v from ⟨q.out, rfl⟩))
  invFun := Quotient.lift (fun v => Quotient.mk _ (orbitQuotMk H v)) (by
    rintro v w ⟨g, rfl⟩
    exact Quotient.sound (show MulAction.orbitRel (G ⧸ H) _ (orbitQuotMk H (g • w))
      (orbitQuotMk H w) from ⟨(g : G ⧸ H), rfl⟩))
  left_inv a := by
    induction a using Quotient.inductionOn' with
    | h b => induction b using Quotient.inductionOn' with
      | h v => rfl
  right_inv a := by
    induction a using Quotient.inductionOn' with
    | h v => rfl

@[simp]
theorem quotientQuotientEquiv_mk (v : ι) :
    quotientQuotientEquiv ι H (orbitQuotMk (G ⧸ H) (orbitQuotMk H v)) = orbitQuotMk G v :=
  rfl

variable [DecidableEq (MulAction.orbitRel.Quotient H ι)] [DecidableEq ι]
  [DecidableEq (MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H ι))]
  [DecidableEq (MulAction.orbitRel.Quotient G ι)]

omit [DecidableEq ι] in
/-- The faces of `(K/G')/(G/G')` are the faces of `K/G`. -/
theorem mem_quotient_quotient_iff
    (s : Finset (MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H ι))) :
    s ∈ (K.quotient H).quotient (G ⧸ H) ↔
      s.map (quotientQuotientEquiv ι H).toEmbedding ∈ K.quotient G := by
  rw [mem_quotient_iff_image, mem_quotient_iff_image, Finset.map_eq_image]
  constructor
  · rintro ⟨s', hs', rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_quotient_iff_image.mp hs'
    refine ⟨σ, hσ, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    rfl
  · rintro ⟨σ, hσ, hσs⟩
    refine ⟨σ.image (orbitQuotMk H), mem_quotient_iff_image.mpr ⟨σ, hσ, rfl⟩, ?_⟩
    have := congrArg (Finset.image (quotientQuotientEquiv ι H).symm) hσs
    rw [Finset.image_image, Finset.image_image, Equiv.coe_toEmbedding,
      Equiv.symm_comp_self, Finset.image_id] at this
    rw [← this, Finset.image_image]
    rfl

omit [DecidableEq ι] [DecidableEq (MulAction.orbitRel.Quotient H ι)]
  [DecidableEq (MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H ι))]
  [DecidableEq (MulAction.orbitRel.Quotient G ι)] in
/-- **`K/G ≅ (K/G')/(G/G')`** (Bredon, p. 131), for the absolute chains. -/
def relChainComplexQuotientQuotientIso [LinearOrder (MulAction.orbitRel.Quotient H ι)]
    [LinearOrder (MulAction.orbitRel.Quotient (G ⧸ H) (MulAction.orbitRel.Quotient H ι))]
    [LinearOrder (MulAction.orbitRel.Quotient G ι)] (R : Type v) [Ring R] :
    relChainComplex ((K.quotient H).quotient (G ⧸ H)) ⊥ R ≅ relChainComplex (K.quotient G) ⊥ R :=
  relChainComplexIsoOfEquiv R _ _ _ _ (quotientQuotientEquiv ι H)
    (mem_quotient_quotient_iff H) (fun _ => ⟨fun h => h.elim, fun h => h.elim⟩)

end Tower

section Helpers

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι]

/-- `∅/G = ∅`. -/
theorem preQuotient_bot : preQuotient G (⊥ : PreAbstractSimplicialComplex ι) = ⊥ :=
  eq_bot_iff.mpr fun _ h => by
    obtain ⟨_, hσ, _⟩ := mem_preQuotient_iff.mp h
    exact hσ.elim

/-- Rank zero means zero. -/
theorem subsingleton_of_rankENat_eq_zero {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (h : rankENat k M = 0) : Subsingleton M := by
  rw [rankENat, Cardinal.toENat_eq_zero] at h
  exact rank_zero_iff.mp h

/-- The ranks of a point. -/
theorem tsum_Ici_point (n : ℕ) :
    ∑' j : Set.Ici n, ((if (j : ℕ) = 0 then 1 else 0 : ℕ) : ℕ∞) ≤ 1 := by
  rw [tsum_Ici_eq_sum_Ico (f := fun j => ((if j = 0 then 1 else 0 : ℕ) : ℕ∞)) n 1
    fun j hj => by simp [show j ≠ 0 by omega]]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Finset.Ico_eq_empty_of_le hn]
    simp

/-- Mod `p` homology disks do not depend on the vertex order. -/
theorem isModHomologyDisk_of_order {p : ℕ} [Fact p.Prime] {κ : Type u} (o₁ o₂ : LinearOrder κ)
    (K : AbstractSimplicialComplex κ) (L : PreAbstractSimplicialComplex κ) (n : ℕ)
    (h : @IsModHomologyDisk p κ o₁ K L n) : @IsModHomologyDisk p κ o₂ K L n := by
  let e := @relChainComplexIsoOfEquiv κ κ o₁ o₂ (ZMod p) _ K L K L (Equiv.refl κ)
    (fun s => by simp) (fun s => by simp)
  exact @IsModHomologyDisk.of_iso p _ κ κ o₁ o₂ K L K L e n h

end Helpers

section PrimeOrder

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [Finite G] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]

/-- **Mod `p` acyclicity passes to the orbit complex, `G` of prime order** (Bredon, proof of
Theorem III.5.4, p. 131): III.4.1 with `ρ = σ` and (3.4) give `H(K*, K^G; 𝔽_p) = 0`, and `K^G` is
mod `p` acyclic by III.5.2, so `K*` is. -/
theorem quotient_isModHomologyDisk_of_card_eq_prime (hG : Nat.card G = p)
    (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (hac : IsModHomologyDisk p K ⊥ 0) :
    IsModHomologyDisk p (K.quotient G) ⊥ 0 := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS : SmithHypotheses K p g := SmithHypotheses.of_isRegularAction hG hg
  have hLK : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  have hp2 := (Fact.out : p.Prime).two_le
  -- `K^G` is mod `p` acyclic (III.5.2 with `n = 0`)
  obtain ⟨r, hr, hF, -⟩ := fixed_isModHomologyDisk (p := p) (Nat.card G) rfl
    (IsPGroup.of_card (n := 1) (by rw [hG, pow_one])) K ⊥
    (smulStrictMonoOnFaces_of_isOrbitOrder IsRegularAction.conditionA') hK hac
  obtain rfl : r = 0 := by omega
  -- `H^σ = 0` (III.4.1)
  have hσ : ∀ n, Subsingleton (smithHomology K ⊥ p g (p - 1) n) := fun n => by
    have h := floyd_rank_inequality (L := ⊥) hS hK (i := p - 1) (by omega) le_rfl n
    have hsum : ∑' j : Set.Ici n, rankENat (ZMod p) (fixedHomology K ⊥ p G j) =
        ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K ⊥ p j) :=
      tsum_congr fun j => (hF j).trans (hac j).symm
    rw [hsum] at h
    have hfin : ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K ⊥ p j) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENat.one_ne_top ?_
      refine le_of_eq_of_le (tsum_congr fun j => hac j) (tsum_Ici_point n)
    refine subsingleton_of_rankENat_eq_zero (k := ZMod p) ?_
    have h0 : rankENat (ZMod p) (smithHomology K ⊥ p g (p - 1) n) +
        ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K ⊥ p j) ≤
          0 + ∑' j : Set.Ici n, rankENat (ZMod p) (relHomology K ⊥ p j) := by
      rwa [zero_add]
    exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_right hfin).mp h0)
  -- `H(K*, K^G) = 0` by (3.4)
  have hrel : ∀ n, IsZero ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K ⊥)) (ZMod p)).homology n) := fun n => by
    rw [ModuleCat.isZero_iff_subsingleton]
    have := hσ n
    exact (smithHomologySigmaIso hLK hS n).symm.toLinearEquiv.toEquiv.subsingleton
  -- the sequence of the triple `(K*, K^G, ∅)`
  have hex := quotientTripleShortComplex_shortExact (K := K) (L := ⊥) (G := G) hLK (ZMod p)
  intro j
  have hepi : Epi (HomologicalComplex.homologyMap
      (quotientTripleShortComplex (K := K) (L := ⊥) (G := G) hLK (ZMod p)).f j) :=
    (hex.homology_exact₂ j).epi_f ((hrel j).eq_of_tgt _ _)
  have hmono : Mono (HomologicalComplex.homologyMap
      (quotientTripleShortComplex (K := K) (L := ⊥) (G := G) hLK (ZMod p)).f j) :=
    (hex.homology_exact₁ (j + 1) j rfl).mono_g ((hrel (j + 1)).eq_of_src _ _)
  have hiso := isIso_of_mono_of_epi (HomologicalComplex.homologyMap
      (quotientTripleShortComplex (K := K) (L := ⊥) (G := G) hLK (ZMod p)).f j)
  have hrank := rankENat_congr (asIso (HomologicalComplex.homologyMap
      (quotientTripleShortComplex (K := K) (L := ⊥) (G := G) hLK (ZMod p)).f j)).toLinearEquiv
  have hF' := hF j
  rw [preFixedComplex_bot] at hF'
  change rankENat (ZMod p) ((relChainComplex (fixedComplex G K) (preFixedComplex G ⊥)
    (ZMod p)).homology j) = rankENat (ZMod p) ((relChainComplex (K.quotient G)
    (preQuotient G ⊥) (ZMod p)).homology j) at hrank
  rw [preFixedComplex_bot, preQuotient_bot] at hrank
  rw [← hrank, hF']

end PrimeOrder

section PGroup

/-- For the trivial group, `K/G ≅ K`. -/
def trivialOrbitEquiv {ι : Type u} {G : Type*} [Group G] [MulAction G ι] [Subsingleton G] :
    MulAction.orbitRel.Quotient G ι ≃ ι where
  toFun := Quotient.lift id fun _ _ ⟨g, hg⟩ => by
    simp only at hg
    rw [Subsingleton.elim g 1, one_smul] at hg
    exact hg.symm
  invFun := orbitQuotMk G
  left_inv q := Quotient.inductionOn' q fun _ => rfl
  right_inv _ := rfl

theorem mem_quotient_trivial_iff {ι : Type u} {G : Type*} [Group G] [MulAction G ι]
    [Subsingleton G] [DecidableEq (MulAction.orbitRel.Quotient G ι)] [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (s : Finset (MulAction.orbitRel.Quotient G ι)) :
    s ∈ K.quotient G ↔ s.map (trivialOrbitEquiv (G := G)).toEmbedding ∈ K := by
  rw [mem_quotient_iff_image, Finset.map_eq_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : (⇑(trivialOrbitEquiv (G := G)).toEmbedding ∘ orbitQuotMk G : ι → ι) = id :=
      funext fun _ => rfl
    rw [this, Finset.image_id]
    exact hσ
  · intro hs
    refine ⟨_, hs, ?_⟩
    rw [Finset.image_image]
    have : ((orbitQuotMk G : ι → _) ∘ ⇑(trivialOrbitEquiv (G := G)).toEmbedding) = id :=
      funext fun q => (trivialOrbitEquiv (G := G)).symm_apply_apply q
    rw [this, Finset.image_id]

/-- **Mod `p` acyclicity passes to the orbit complex of a `p`-group** (Bredon, proof of Theorem
III.5.4, p. 131), for any vertex orders: by induction on `|G|`, with a normal subgroup `G'` of
order `p` and `K/G ≅ (K/G')/(G/G')`. -/
theorem quotient_isModHomologyDisk_of_isPGroup {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ {G : Type*} [Group G] [Finite G], Nat.card G = m → IsPGroup p G →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction G ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K G] [LinearOrder (MulAction.orbitRel.Quotient G ι)],
      (∃ N, ∀ s ∈ K, s.card ≤ N) → IsModHomologyDisk p K ⊥ 0 →
        IsModHomologyDisk p (K.quotient G) ⊥ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G _ _ hm hG ι oι _ K _ oQ hK hac
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · exact IsModHomologyDisk.of_iso (relChainComplexIsoOfEquiv (ZMod p) (K.quotient G) ⊥ K ⊥
      (trivialOrbitEquiv (G := G)) mem_quotient_trivial_iff
      (fun _ => ⟨fun h => h.elim, fun h => h.elim⟩)).symm hac
  · obtain ⟨H, hHn, hHp⟩ := exists_normal_subgroup_card_eq_prime hG
    let o₁ : LinearOrder ι := orbitLinearOrder H ι
    let o₂ : LinearOrder (MulAction.orbitRel.Quotient H ι) := orbitQuotientLinearOrder H ι
    have : @IsOrbitOrder H ι _ _ o₁ o₂ := isOrbitOrder_orbitLinearOrder H ι
    have hac₁ := isModHomologyDisk_of_order oι o₁ K ⊥ 0 hac
    have hH := @quotient_isModHomologyDisk_of_card_eq_prime ι o₁ H _ _ _ K _ o₂ this p _ hHp hK
      hac₁
    have hcard : Nat.card (G ⧸ H) < m := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hHp, ← hm] at *
      have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      have := (Fact.out : p.Prime).one_lt
      nlinarith
    obtain ⟨N, hN⟩ := hK
    let o₃ : LinearOrder (MulAction.orbitRel.Quotient (G ⧸ H)
      (MulAction.orbitRel.Quotient H ι)) := orbitQuotientLinearOrder _ _
    have hGH := @ih _ hcard (G ⧸ H) _ _ rfl (hG.to_quotient H) _ o₂ _ (K.quotient H)
      (isRegularAction_quotient H) o₃ ⟨N, card_le_of_mem_quotient hN⟩ hH
    exact IsModHomologyDisk.of_iso (relChainComplexQuotientQuotientIso H (ZMod p)) hGH

end PGroup

section Sylow

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  (K : AbstractSimplicialComplex ι) [IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι] {p : ℕ} [Fact p.Prime]

/-- A complex whose `H_0` has rank one has a vertex. -/
theorem nonempty_of_isModHomologyDisk {κ : Type u} [LinearOrder κ]
    {K' : AbstractSimplicialComplex κ} (h : IsModHomologyDisk p K' ⊥ 0) : Nonempty κ := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have := subsingleton_homology_of_isEmpty K' (k := ZMod p) ⊥ 0
  have h0 := h 0
  rw [rankENat_eq_zero] at h0
  simp at h0

/-- **Mod `p` acyclicity passes to the orbit complex of a finite group** (Bredon, proof of
Theorem III.5.4, p. 131): for a Sylow `p`-subgroup `P`, `K/P` is mod `p` acyclic, and by (2.6)
`H(K/G; 𝔽_p)` is a quotient of `H(K/P; 𝔽_p)` since `[G : P]` is prime to `p`. -/
theorem quotient_isModHomologyDisk (hK : ∃ N, ∀ s ∈ K, s.card ≤ N)
    (hac : IsModHomologyDisk p K ⊥ 0) : IsModHomologyDisk p (K.quotient G) ⊥ 0 := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let _ := orbitQuotientLinearOrder (P : Subgroup G) ι
  have hP := quotient_isModHomologyDisk_of_isPGroup (Nat.card P) rfl P.isPGroup K hK hac
  have hLK : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
    fun _ h => h.elim
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  have hsurj := fun j => surjective_subgroupQuotientHomologyMap (L := ⊥) hLK (P : Subgroup G)
    hunit j
  have hle : ∀ j, rankENat (ZMod p) ((relChainComplex (K.quotient G) ⊥ (ZMod p)).homology j) ≤
      rankENat (ZMod p) ((relChainComplex (K.quotient (P : Subgroup G)) ⊥ (ZMod p)).homology j) :=
    fun j => by
      have h1 : rankENat (ZMod p)
          ((relChainComplex (K.quotient G) (preQuotient G ⊥) (ZMod p)).homology j) ≤
          rankENat (ZMod p) ((relChainComplex (K.quotient (P : Subgroup G))
            (preQuotient (P : Subgroup G) ⊥) (ZMod p)).homology j) :=
        OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_surjective _ (hsurj j))
      rwa [preQuotient_bot, preQuotient_bot] at h1
  obtain ⟨v⟩ := nonempty_of_isModHomologyDisk hac
  intro j
  refine le_antisymm ((hle j).trans (hP j).le) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using one_le_rankENat_homology_zero (K.quotient G) (k := ZMod p) (orbitQuotMk G v)
  · simp [hj.ne']

end Sylow

section Augmentation

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  (L : PreAbstractSimplicialComplex ι) (R : Type v) [Ring R]

/-- The augmentation `C_0(K, L; R) → R`, summing the coefficients (meaningful for `L = ∅`). -/
def relAugmentation : RelChain K L R 0 →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => 1

omit [LinearOrder ι] in
@[simp]
theorem relAugmentation_single (c : RelCell K L 0) (r : R) :
    relAugmentation K L R (single c r) = r := by
  simp [relAugmentation]

theorem relAugmentation_boundary (y : RelChain K ⊥ R 1) :
    relAugmentation K ⊥ R (RelChain.boundary R 0 y) = 0 := by
  have hbot : ∀ d : RealizationCell K 0, d.1.1 ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
    fun _ h => h.elim
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single c r =>
    rw [RelChain.boundary_single, map_sum, Fin.sum_univ_two,
      RelChain.proj_single_of_notMem (hbot (c.cell.face 0)),
      RelChain.proj_single_of_notMem (hbot (c.cell.face 1))]
    simp

/-- `(K, L)` has vanishing **reduced homology** over `R`: `H_i(K, L; R) = 0` for `i ≥ 1`, and in
degree `0` the augmentation `C_0 → R` is onto with kernel the boundaries. For `L = ∅` this is
`H̃_i(K; R) = 0` for all `i` (including `H̃_{-1}`, so `K` is nonempty if `R ≠ 0`). -/
def IsReducedAcyclic : Prop :=
  (∀ i, Subsingleton ((relChainComplex K L R).homology (i + 1))) ∧
    (∀ x : RelChain K L R 0, relAugmentation K L R x = 0 →
      ∃ y, RelChain.boundary R 0 y = x) ∧
    Function.Surjective (relAugmentation K L R)

/-- `K` is **acyclic over `R`**: `H̃_i(K; R) = 0` for all `i`. In terms of the chains
`TopComb.SetChain` this is the condition `SetChain.Acyc` for all numbers of vertices. -/
abbrev IsAcyclic : Prop :=
  IsReducedAcyclic K ⊥ R

variable {K R}

/-- `H_0(K; R) ≅ R` for an acyclic complex, through the augmentation. -/
def homologyZeroEquivOfIsAcyclic (h : IsAcyclic K R) :
    (relChainComplex K ⊥ R).homology 0 ≃ₗ[R] R := by
  let X := relChainComplex K ⊥ R
  let φ : X.X 0 ⟶ ModuleCat.of R (ULift.{u} R) :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ relAugmentation K ⊥ R)
  have hφ : X.d 1 0 ≫ φ = 0 := by
    ext y
    exact relAugmentation_boundary K R y
  have hiso := (ChainComplex.isIso_descOpcycles_iff X φ hφ).mpr
    ⟨by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact h.2.1 x (congrArg ULift.down hx),
    (ModuleCat.epi_iff_surjective _).mpr fun r => by
      obtain ⟨x, hx⟩ := h.2.2 r.down
      exact ⟨x, congrArg ULift.up hx⟩⟩
  exact (X.isoHomologyι₀ ≪≫ asIso (X.descOpcycles φ 1 (by simp) hφ)).toLinearEquiv.trans
    ULift.moduleEquiv

/-- An acyclic complex over a field is a mod `p` homology `0`-disk. -/
theorem isModHomologyDisk_of_isAcyclic {p : ℕ} [Fact p.Prime] (h : IsAcyclic K (ZMod p)) :
    IsModHomologyDisk p K ⊥ 0 := by
  intro j
  rcases j with _ | i
  · let e := homologyZeroEquivOfIsAcyclic h
    have : FiniteDimensional (ZMod p) ((relChainComplex K ⊥ (ZMod p)).homology 0) :=
      e.symm.finiteDimensional
    rw [rankENat_eq_finrank, e.finrank_eq]
    simp
  · have := h.1 i
    simp

end Augmentation

section Coefficients

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} (p : ℕ) [Fact p.Prime]

omit [LinearOrder ι] in
theorem relAugmentation_reduction (x : RelChain K ⊥ ℤ 0) :
    relAugmentation K ⊥ (ZMod p) (reduction p 0 x) = (relAugmentation K ⊥ ℤ x : ZMod p) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Int.cast_add]
  | single c r => rw [reduction_single, relAugmentation_single, relAugmentation_single]

/-- Multiplication by `n` is onto if multiplication by every prime is. -/
theorem surjective_nsmul_of_prime {M : Type*} [AddCommGroup M]
    (h : ∀ q : ℕ, q.Prime → Function.Surjective fun x : M => q • x) :
    ∀ n : ℕ, n ≠ 0 → Function.Surjective fun x : M => n • x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases eq_or_ne n 1 with rfl | h1
  · exact fun y => ⟨y, one_smul ℕ y⟩
  · have hq := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      exact hn hm
    have hlt : m < n := by
      conv_rhs => rw [hm]
      exact lt_mul_left (Nat.pos_of_ne_zero hm0) hq.one_lt
    intro y
    obtain ⟨z, rfl⟩ := ih m hlt hm0 y
    obtain ⟨x, rfl⟩ := h _ hq z
    refine ⟨x, ?_⟩
    change n • x = m • (n.minFac • x)
    rw [smul_smul, mul_comm m, ← hm]

/-- **An integrally acyclic complex is mod `p` acyclic**, by the coefficient sequence. -/
theorem isAcyclic_zmod_of_isAcyclic_int (h : IsAcyclic K ℤ) : IsAcyclic K (ZMod p) := by
  have hex := coefficientShortComplex_shortExact (K := K) (L := ⊥) p
  -- `p` is injective on `H_i(K; ℤ)`
  have hmap : ∀ i, HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K ⊥ ℤ)) i =
      p • 𝟙 _ := fun i => by
    change (HomologicalComplex.homologyFunctor _ _ i).map (p • 𝟙 _) = _
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmono : ∀ i, Mono (HomologicalComplex.homologyMap (coefficientShortComplex K ⊥ p).f i) := by
    intro i
    change Mono (HomologicalComplex.homologyMap (p • 𝟙 (relChainComplex K ⊥ ℤ)) i)
    rw [hmap, ModuleCat.mono_iff_injective]
    rcases i with _ | i
    · intro x y hxy
      let e := homologyZeroEquivOfIsAcyclic h
      have h' := congrArg e hxy
      change e (p • x) = e (p • y) at h'
      rw [map_nsmul, map_nsmul] at h'
      exact e.injective (nsmul_right_injective (M := ℤ) (Fact.out : p.Prime).ne_zero h')
    · have : Subsingleton ((relChainComplex K ⊥ ℤ).homology (i + 1)) := h.1 i
      exact fun x y _ => Subsingleton.elim x y
  refine ⟨fun i => ?_, fun x hx => ?_, fun r => ?_⟩
  · -- `H_{i+1}(K; 𝔽_p) = 0`
    have hz : IsZero ((modPChainComplex K ⊥ p).homology (i + 1)) := by
      refine (hex.homology_exact₃ (i + 1) i rfl).isZero_X₂ ?_ ?_
      · have : Subsingleton ((coefficientShortComplex K ⊥ p).X₂.homology (i + 1)) := h.1 i
        exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
      · exact ((hex.homology_exact₁ (i + 1) i rfl).mono_g_iff).mp (hmono i)
    have hz' := IsZero.of_iso hz (modPHomologyIso (K := K) (L := ⊥) p (i + 1)).symm
    have := ModuleCat.isZero_iff_subsingleton.mp hz'
    exact this
  · -- exactness in degree `0`
    obtain ⟨x', rfl⟩ := reduction_surjective (K := K) (L := ⊥) p 0 x
    rw [relAugmentation_reduction, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨c₀, hc₀⟩ : ∃ c : RelCell K ⊥ 0, True := by
      obtain ⟨z, hz⟩ := h.2.2 1
      by_contra hne
      push Not at hne
      have : z = 0 := Finsupp.ext fun c => (hne c).elim
      rw [this, map_zero] at hz
      exact zero_ne_one hz
    obtain ⟨y, hy⟩ := h.2.1 (x' - single c₀ (p * m)) (by simp [hm])
    refine ⟨reduction p 1 y, ?_⟩
    rw [← reduction_boundary, hy, map_sub, reduction_single]
    simp
  · obtain ⟨z, hz⟩ := h.2.2 1
    obtain ⟨c₀, -⟩ : ∃ c : RelCell K ⊥ 0, z c ≠ 0 := by
      by_contra hne
      push Not at hne
      have : z = 0 := Finsupp.ext hne
      rw [this, map_zero] at hz
      exact zero_ne_one hz
    exact ⟨single c₀ r, by simp⟩

end Coefficients


section FixedPointHypotheses

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]
  [IsRegularAction K G] [IsInvariant L G] [LinearOrder (MulAction.orbitRel.Quotient G ι)]
  [IsOrbitOrder G ι] (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- **Theorem III.5.5 for a group of prime order** (Bredon, p. 132): if `G` has prime order `p`
and `H_i(K, L; 𝔽_p) = 0` and `H_i(K^G, L^G; 𝔽_p) = 0` for `i ≤ n`, then
`H_i(K/G, L/G; 𝔽_p) = 0` for `i ≤ n`. By the Smith sequences `H^ρ_i(K, L) = 0` for `i ≤ n` and
`ρ = τ^j`; then `H_i(K*, K^G ∪ L*) = H^σ_i(K, L) = 0` by (3.4), and the sequence of the triple
`(K*, K^G ∪ L*, L*)` gives the claim. -/
theorem quotient_subsingleton_homology_of_card_eq_prime [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p) (n : ℕ)
    (hKL : ∀ i ≤ n, Subsingleton ((relChainComplex K L (ZMod p)).homology i))
    (hF : ∀ i ≤ n, Subsingleton
      ((relChainComplex (fixedComplex G K) (preFixedComplex G L) (ZMod p)).homology i)) :
    ∀ i ≤ n, Subsingleton
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology i) := by
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨g, hg⟩ := (isCyclic_of_prime_card (p := Nat.card G) rfl).exists_generator
  have hS : SmithHypotheses K p g := SmithHypotheses.of_isRegularAction hG hg
  -- `H^ρ_k(K, L) = 0` for `k ≤ n` and every `ρ = τ^j`
  have hρ : ∀ k ≤ n, ∀ j, 1 ≤ j → j ≤ p - 1 → Subsingleton (smithHomology K L p g j k) := by
    intro k
    induction k with
    | zero =>
      intro _ j hj hjp
      have hex := smithShortComplex_shortExact (L := L) hS hj hjp
      have := hex.epi_g
      have hepi : Epi (HomologicalComplex.homologyMap
          (smithShortComplex K L p hS hj (hjp.trans (Nat.sub_le p 1))).g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 fun j hj => by
          simp only [ComplexShape.down_Rel] at hj
          omega
      have hsurj := (ModuleCat.epi_iff_surjective _).mp hepi
      have : Subsingleton ((smithShortComplex K L p hS hj (hjp.trans (Nat.sub_le p 1))).X₂.homology
        0) := hKL 0 (Nat.zero_le n)
      refine ⟨fun x y => ?_⟩
      obtain ⟨x', rfl⟩ := hsurj x
      obtain ⟨y', rfl⟩ := hsurj y
      rw [Subsingleton.elim x' y']
    | succ k ih =>
      intro hk j hj hjp
      have hex := exact_smithProjection_smithConnecting (L := L) hS hj hjp k
      have h1 := hKL (k + 1) hk
      have h2 := ih (by omega) (p - j) (by omega) (by omega)
      have h3 := hF k (by omega)
      have hzero : ∀ x : smithHomology K L p g j (k + 1), x = 0 := fun x => by
        obtain ⟨z, hz⟩ := (hex x).mp (Subsingleton.elim _ _)
        rw [← hz, Subsingleton.elim z 0, map_zero]
      exact ⟨fun x y => by rw [hzero x, hzero y]⟩
  have hp2 := (Fact.out : p.Prime).two_le
  intro i hi
  have hσ := hρ i hi (p - 1) (by omega) le_rfl
  have hrel : IsZero ((relChainComplex (K.quotient G)
      (preQuotient G (fixedSupSubcomplex G K L)) (ZMod p)).homology i) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    exact (smithHomologySigmaIso hLK hS i).symm.toLinearEquiv.toEquiv.subsingleton
  have hfix : IsZero ((relChainComplex (fixedComplex G K) (preFixedComplex G L)
      (ZMod p)).homology i) := by
    have := hF i hi
    exact ModuleCat.isZero_of_subsingleton _
  have hex := (quotientTripleShortComplex_shortExact (K := K) (L := L) (G := G) hLK
    (ZMod p)).homology_exact₂ i
  exact ModuleCat.isZero_iff_subsingleton.mp
    (hex.isZero_X₂ (hfix.eq_of_src _ _) (hrel.eq_of_tgt _ _))

variable [Fintype G]

include hLK in
/-- Bredon, p. 131 (the step from Sylow subgroups): if `[G : H]` is a unit of `R` and
`H_i(K/H, L/H; R) = 0`, then `H_i(K/G, L/G; R) = 0`, by (2.6). -/
theorem quotient_subsingleton_homology_of_subgroup (H : Subgroup G)
    [LinearOrder (MulAction.orbitRel.Quotient H ι)] {R : Type v} [CommRing R]
    (hH : IsUnit (H.index : R)) (i : ℕ)
    (h : Subsingleton ((relChainComplex (K.quotient H) (preQuotient H L) R).homology i)) :
    Subsingleton ((relChainComplex (K.quotient G) (preQuotient G L) R).homology i) :=
  (surjective_subgroupQuotientHomologyMap hLK H hH i).subsingleton

include hLK in
/-- Bredon, p. 132, the integral clause of Theorem III.5.5 (and the integral step of III.5.4):
if `H_i(K/G, L/G; 𝔽_q) = 0` for every prime `q` and `H_i(K, L; ℤ) = 0`, then
`H_i(K/G, L/G; ℤ) = 0`: the group is divisible by the coefficient sequences, and
`|G| = π_* μ_*` by (2.2). -/
theorem quotient_subsingleton_homology_int (i : ℕ)
    (hmod : ∀ q : ℕ, (hq : q.Prime) → Subsingleton
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod q)).homology i))
    (hint : Subsingleton ((relChainComplex K L ℤ).homology i)) :
    Subsingleton ((relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i) := by
  have hp : ∀ q : ℕ, q.Prime → Function.Surjective fun x :
      (relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i => q • x := fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    exact surjective_smul_of_subsingleton_modP q i (hmod q hq)
  have hG := surjective_nsmul_of_prime hp (Fintype.card G) Fintype.card_ne_zero
  have hzero : ∀ x : (relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i,
      x = 0 := fun x => by
    obtain ⟨z, rfl⟩ := hG x
    change Fintype.card G • z = 0
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← quotientHomologyMap_transfer hLK ℤ z,
      Subsingleton.elim ((transfer G hLK ℤ i).hom z) 0, map_zero]
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩

end FixedPointHypotheses

section Theorem

variable {ι : Type u} [LinearOrder ι] {G : Type*} [Group G] [Fintype G] [MulAction G ι]
  {K : AbstractSimplicialComplex ι} [IsRegularAction K G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]

omit [LinearOrder ι] in
private theorem hLK_bot : (⊥ : PreAbstractSimplicialComplex ι) ≤ K.toPreAbstractSimplicialComplex :=
  fun _ h => h.elim

omit [Fintype G] in
/-- The augmentation of `K/G` after `π` is the augmentation of `K`. -/
theorem relAugmentation_quotientChainMap (R : Type v) [CommRing R] (x : RelChain K ⊥ R 0) :
    relAugmentation (K.quotient G) (preQuotient G ⊥) R (quotientChainMap (G := G) R 0 x) =
      relAugmentation K ⊥ R x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single c r =>
    rw [quotientChainMap_single_eq hLK_bot, relAugmentation_single, relAugmentation_single]

omit [Fintype G] in
/-- Vanishing reduced homology in degrees `0` and `−1` passes to `K/G`: `π` is onto and preserves
the augmentation. -/
theorem quotient_reducedAcyclic_zero (R : Type v) [CommRing R] (h : IsAcyclic K R) :
    (∀ x : RelChain (K.quotient G) (preQuotient G ⊥) R 0,
      relAugmentation (K.quotient G) (preQuotient G ⊥) R x = 0 →
        ∃ y, RelChain.boundary R 0 y = x) ∧
      Function.Surjective (relAugmentation (K.quotient G) (preQuotient G ⊥) R) := by
  refine ⟨fun x hx => ?_, fun r => ?_⟩
  · obtain ⟨x', rfl⟩ := quotientChainMap_surjective (G := G) hLK_bot R 0 x
    rw [relAugmentation_quotientChainMap] at hx
    obtain ⟨y, rfl⟩ := h.2.1 x' hx
    exact ⟨quotientChainMap (G := G) R 1 y,
      LinearMap.congr_fun (boundary_comp_quotientChainMap (K := K) (L := ⊥) (G := G) R 0) y⟩
  · obtain ⟨x, rfl⟩ := h.2.2 r
    exact ⟨_, relAugmentation_quotientChainMap R x⟩

/-- **Theorem III.5.4** (Bredon, p. 131): if a finite group `G` acts regularly on a
finite-dimensional complex `K` (with an orbit-compatible vertex order) which is acyclic over the
integers, then `K/G` is acyclic over the integers. -/
theorem isAcyclic_quotient (hK : ∃ N, ∀ s ∈ K, s.card ≤ N) (h : IsAcyclic K ℤ) :
    IsAcyclic (K.quotient G) ℤ := by
  suffices hs : IsReducedAcyclic (K.quotient G) (preQuotient G ⊥) ℤ by
    rwa [preQuotient_bot] at hs
  obtain ⟨h0, h1⟩ := quotient_reducedAcyclic_zero (G := G) ℤ h
  refine ⟨fun i => quotient_subsingleton_homology_int hLK_bot (i + 1) (fun q hq => ?_) (h.1 i),
    h0, h1⟩
  have : Fact q.Prime := ⟨hq⟩
  have hd := quotient_isModHomologyDisk (G := G) K hK
    (isModHomologyDisk_of_isAcyclic (isAcyclic_zmod_of_isAcyclic_int q h))
  rw [preQuotient_bot]
  exact subsingleton_of_rankENat_eq_zero (k := ZMod q) (by rw [hd (i + 1)]; simp)

end Theorem

end TopComb.Smith
