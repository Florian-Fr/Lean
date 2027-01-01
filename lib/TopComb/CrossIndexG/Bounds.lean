module

public import TopComb.CrossIndexG.Basic
public import TopComb.Index.CrossIndex
public import Mathlib.Order.KrullDimension
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Data.ENat.Lattice

/-!
# Height bound, `Q_n G`, compactness, and the ℤ/2 cross-index

Results of arXiv:2605.12909 (V. Bui, H. R. Daneshpajouh, R. Karasev, *The mapping index through the
lens of the cross-index*), Sections 2.2–2.4, for an arbitrary group `G`.

* `exists_sign`: a free `G`-set has an equivariant map to `G` (a choice of orbit representatives).
* `xind_le_krullDim` (**Proposition 2.7**): a free `G`-poset satisfies `xind P ≤ h(P)`, where the
  height `h(P)` is Mathlib's `Order.krullDim P` (the supremum of the lengths `l` of chains
  `x₀ < ⋯ < x_l`, `⊥` for the empty poset and `⊤` for unbounded lengths), so that no finiteness
  is assumed.
* `xind_Qn` (**Proposition 2.11**): `xind Q_n G = n` for a nontrivial group `G`, by the
  combinatorial argument of the paper. For the trivial group `Q_n G` is a chain and has
  cross-index `0`.
* `xind_eq_iSup_finite` (**Theorem 2.10**, compactness principle): for a finite group `G` and a
  `G`-poset `P` (not necessarily finite), `xind P` is the supremum of the cross-indices of the
  finite `G`-invariant subposets. The proof is the paper's: the maps `P → Q_n G` form a compact
  space by Tychonoff's theorem (`Function.compactSpace`, `Q_n G` finite and discrete), the maps
  that are monotone and equivariant on a finite set `F` form a closed set, and these closed sets
  have the finite intersection property (`xind_le_of_forall_finite`). Every finite set lies in
  the finite `G`-invariant set `G • F` (`orbitClosure`); this uses the finiteness of `G`. For an
  infinite group the statement fails: a free action of `ℤ` has no nonempty finite invariant
  subsets.
* `succ_xind_units_eq_crossLevels`: for `G = ℤˣ` (the group of order two) and a finite free
  `G`-poset, the cross-index agrees with `TopComb.CrossIndex.crossIndex` of Simonyi, Tardif and
  Zsbán for the involution `p ↦ (-1) • p`; `xind_units_eq_iff_crossIndex`.
-/

@[expose] public section

namespace TopComb.CrossIndexG

section Height

variable {G : Type*} [Group G] {P : Type*}

/-! ### Signs from orbit representatives -/

/-- Two elements of `G` that move the same point of a free `G`-set to the same point are equal. -/
theorem eq_of_smul_eq_smul [MulAction G P] (hP : IsFreeAction G P) {a b : G} {x : P}
    (h : a • x = b • x) : a = b := by
  have : (b⁻¹ * a) • x = x := by rw [mul_smul, h, inv_smul_smul]
  have h1 := hP this
  calc a = b * (b⁻¹ * a) := (mul_inv_cancel_left b a).symm
    _ = b := by rw [h1, mul_one]

/-- A free `G`-set has an equivariant map to `G`: send `g • r` to `g`, for a representative `r`
of each orbit. -/
theorem exists_sign [MulAction G P] (hP : IsFreeAction G P) :
    ∃ s : P → G, ∀ (g : G) p, s (g • p) = g * s p := by
  classical
  let r : P → P := fun p => (Quotient.mk (MulAction.orbitRel G P) p).out
  have hr : ∀ p, ∃ g : G, g • r p = p := fun p => by
    have h : MulAction.orbitRel G P (r p) p := Quotient.mk_out (s := MulAction.orbitRel G P) p
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  have hrs : ∀ (g : G) p, r (g • p) = r p := fun g p => by
    simp only [r]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit p g))
  obtain ⟨s, hs⟩ : ∃ s : P → G, ∀ p, s p • r p = p :=
    ⟨fun p => Classical.choose (hr p), fun p => Classical.choose_spec (hr p)⟩
  refine ⟨s, fun g p => eq_of_smul_eq_smul hP (x := r p) ?_⟩
  have h1 := hs (g • p)
  rw [hrs] at h1
  rw [h1, mul_smul, hs]

/-! ### Proposition 2.7 -/

/-- The action of `g` as an order isomorphism of a `G`-poset. -/
def smulOrderIso [Preorder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (g : G) :
    P ≃o P where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := gsmul_le_gsmul_iff g

/-- The height of an element is invariant under the action. -/
theorem height_smul [Preorder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)] (g : G)
    (p : P) : Order.height (g • p) = Order.height p :=
  Order.height_orderIso (smulOrderIso g) p

/-- **Proposition 2.7.** A free `G`-poset has cross-index at most its height
`h(P) = Order.krullDim P` (in `WithBot ℕ∞`, so posets of infinite height are included). -/
theorem xind_le_krullDim [PartialOrder P] [MulAction G P] [CovariantClass G P (· • ·) (· ≤ ·)]
    (hP : IsFreeAction G P) : xind G P ≤ Order.krullDim P := by
  rcases isEmpty_or_nonempty P with hE | hN
  · rw [xind_eq_bot]; exact bot_le
  have hne : Order.krullDim P ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hne
  induction d using ENat.recTopCoe with
  | top => rw [← hd]; exact le_top
  | coe h =>
    rw [← hd]
    obtain ⟨s, hs⟩ := exists_sign hP
    have hle : ∀ p : P, Order.height p ≤ h := fun p => by
      have := Order.height_le_krullDim p
      rw [← hd] at this
      exact_mod_cast this
    have hfin : ∀ p : P, Order.height p < ⊤ := fun p =>
      (hle p).trans_lt (ENat.natCast_lt_top h)
    let v : P → Fin (h + 1) := fun p =>
      ⟨(Order.height p).toNat, by
        have := ENat.toNat_le_of_le_natCast (hle p)
        omega⟩
    have hv : ∀ (g : G) p, v (g • p) = v p := fun g p => by
      simp only [v, height_smul]
    refine xind_le_of_map (GMap.ofSignVal s v hs hv fun p q hpq => ?_)
    rcases hpq.eq_or_lt with rfl | hlt
    · exact .inl ⟨rfl, rfl⟩
    · right
      have := Order.height_strictMono hlt (hfin p)
      change (Order.height p).toNat < (Order.height q).toNat
      have e1 := ENat.natCast_toNat (hfin p).ne
      have e2 := ENat.natCast_toNat (hfin q).ne
      rw [← e1, ← e2] at this
      exact_mod_cast this

/-! ### Proposition 2.11 -/

/-- **Proposition 2.11.** `xind Q_n G = n` for a nontrivial group `G`. -/
theorem xind_Qn [Nontrivial G] (n : ℕ) : xind G (Qn G n) = n := by
  refine le_antisymm (xind_le_of_map (GMap.id G _)) (natCast_le_xind_iff.mpr fun m hm => ?_)
  refine ⟨fun f => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let φ : Fin (n + 1) → Fin (m + 1) := fun i => (f ⟨1, i⟩).val
  have hφ : StrictMono φ := fun i j hij => by
    apply Qn.val_lt_of_le_of_le_smul hg (f.monotone (.inr hij))
    rw [← f.map_smul]
    exact f.monotone (.inr hij)
  have := Fintype.card_le_of_injective φ hφ.injective
  simp only [Fintype.card_fin] at this
  omega

end Height

section Compactness

variable {G : Type*} [Group G] {P : Type*} [MulAction G P]

/-! ### Orbit closures -/

/-- The `G`-saturation `G • S = ⋃ g, g • S` of a set, as a `G`-invariant subset. -/
def orbitClosure (S : Set P) : SubMulAction G P where
  carrier := ⋃ g : G, (g • ·) '' S
  smul_mem' c x hx := by
    obtain ⟨g, s, hs, rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨c * g, s, hs, mul_smul c g s⟩

theorem subset_orbitClosure (S : Set P) : S ⊆ (orbitClosure (G := G) S : Set P) := fun s hs =>
  Set.mem_iUnion.mpr ⟨1, s, hs, one_smul G s⟩

/-- The `G`-saturation of a finite set is finite for a finite group. -/
theorem finite_orbitClosure [Finite G] {S : Set P} (hS : S.Finite) :
    (orbitClosure (G := G) S : Set P).Finite :=
  Set.finite_iUnion fun _ => hS.image _

/-! ### Theorem 2.10 -/

variable [Preorder P]

/-- If every finite `G`-invariant subposet has cross-index at most `n`, then so has `P`
(`G` finite). -/
theorem xind_le_of_forall_finite [Finite G] {n : ℕ}
    (h : ∀ F : SubMulAction G P, (F : Set P).Finite → xind G F ≤ n) : xind G P ≤ n := by
  classical
  let _ : TopologicalSpace (Qn G n) := ⊥
  have : DiscreteTopology (Qn G n) := ⟨rfl⟩
  have hC : ∀ p q : P, IsClosed {φ : P → Qn G n | p ≤ q → φ p ≤ φ q} := by
    intro p q
    by_cases hpq : p ≤ q
    · have : {φ : P → Qn G n | p ≤ q → φ p ≤ φ q} =
          (fun φ : P → Qn G n => (φ p, φ q)) ⁻¹' {x | x.1 ≤ x.2} := by
        ext φ; simp [hpq]
      rw [this]
      exact (isClosed_discrete _).preimage ((continuous_apply p).prodMk (continuous_apply q))
    · have : {φ : P → Qn G n | p ≤ q → φ p ≤ φ q} = Set.univ := by
        ext φ; simp [hpq]
      rw [this]
      exact isClosed_univ
  have hE : ∀ (g : G) (p : P), IsClosed {φ : P → Qn G n | φ (g • p) = g • φ p} := by
    intro g p
    have : {φ : P → Qn G n | φ (g • p) = g • φ p} =
        (fun φ : P → Qn G n => (φ (g • p), φ p)) ⁻¹' {x | x.1 = g • x.2} := rfl
    rw [this]
    exact (isClosed_discrete _).preimage
      ((continuous_apply (g • p)).prodMk (continuous_apply p))
  let M : Finset P → Set (P → Qn G n) := fun F =>
    (⋂ p ∈ F, ⋂ q ∈ F, {φ | p ≤ q → φ p ≤ φ q}) ∩ ⋂ p ∈ F, ⋂ g : G, {φ | φ (g • p) = g • φ p}
  have hcl : ∀ F, IsClosed (M F) := fun F =>
    (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun q =>
      isClosed_iInter fun _ => hC p q).inter
    (isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun g => hE g p)
  have hmem : ∀ F φ, φ ∈ M F ↔ (∀ p ∈ F, ∀ q ∈ F, p ≤ q → φ p ≤ φ q) ∧
      ∀ p ∈ F, ∀ g : G, φ (g • p) = g • φ p := by
    intro F φ
    simp only [M, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hanti : ∀ {F F' : Finset P}, F ⊆ F' → M F' ⊆ M F := by
    intro F F' hFF' φ hφ
    rw [hmem] at hφ ⊢
    exact ⟨fun p hp q hq => hφ.1 p (hFF' hp) q (hFF' hq), fun p hp => hφ.2 p (hFF' hp)⟩
  have hne : ∀ F : Finset P, (M F).Nonempty := by
    intro F
    let A := orbitClosure (G := G) (F : Set P)
    obtain ⟨ψ⟩ := xind_le_iff.mp (h A (finite_orbitClosure F.finite_toSet))
    have hFA : ∀ p ∈ F, p ∈ A := fun p hp => subset_orbitClosure (G := G) (F : Set P) hp
    refine ⟨fun x => if hx : x ∈ A then ψ ⟨x, hx⟩ else ⟨1, 0⟩, (hmem _ _).mpr ⟨?_, ?_⟩⟩
    · intro p hp q hq hpq
      simp only [hFA p hp, hFA q hq, dite_true]
      exact ψ.monotone (show (⟨p, hFA p hp⟩ : A) ≤ ⟨q, hFA q hq⟩ from hpq)
    · intro p hp g
      have hgA : g • p ∈ A := A.smul_mem g (hFA p hp)
      simp only [hgA, hFA p hp, dite_true]
      exact ψ.map_smul g ⟨p, hFA p hp⟩
  have hdir : Directed (· ⊇ ·) M := fun F F' =>
    ⟨F ∪ F', hanti Finset.subset_union_left, hanti Finset.subset_union_right⟩
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed M hdir hne
    (fun F => (hcl F).isCompact) hcl
  have hφ' : ∀ F, φ ∈ M F := fun F => Set.mem_iInter.mp hφ F
  refine xind_le_of_map ⟨⟨φ, fun p q hpq => ?_⟩, fun g p => ?_⟩
  · exact ((hmem _ _).mp (hφ' {p, q})).1 p (by simp) q (by simp) hpq
  · exact ((hmem _ _).mp (hφ' {p})).2 p (by simp) g

/-- **Theorem 2.10 (compactness principle).** For a finite group `G` and a `G`-poset `P`,
`xind P = sup {xind F : F ⊆ P a finite G-invariant subposet}`. -/
theorem xind_eq_iSup_finite [Finite G] :
    xind G P = ⨆ F : {F : SubMulAction G P // (F : Set P).Finite}, xind G F.1 := by
  refine le_antisymm ?_ (iSup_le fun F => xind_subMulAction_le F.1)
  have hle : ∀ F : SubMulAction G P, (F : Set P).Finite →
      xind G F ≤ ⨆ F : {F : SubMulAction G P // (F : Set P).Finite}, xind G F.1 :=
    fun F hF => le_iSup (fun F : {F : SubMulAction G P // (F : Set P).Finite} => xind G F.1)
      ⟨F, hF⟩
  generalize ⨆ F : {F : SubMulAction G P // (F : Set P).Finite}, xind G F.1 = R at hle ⊢
  rcases isEmpty_or_nonempty P with hE | hN
  · rw [xind_eq_bot]; exact bot_le
  obtain ⟨p⟩ := hN
  have hRne : R ≠ ⊥ := by
    intro hb
    let A := orbitClosure (G := G) ({p} : Set P)
    have : Nonempty A := ⟨⟨p, subset_orbitClosure (G := G) _ rfl⟩⟩
    have h1 := hle A (finite_orbitClosure (Set.finite_singleton p))
    rw [hb] at h1
    exact xind_ne_bot (le_bot_iff.mp h1)
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hRne
  induction r using ENat.recTopCoe with
  | top => rw [← hr]; exact le_top
  | coe n =>
    rw [← hr]
    exact xind_le_of_forall_finite fun F hF => (hle F hF).trans hr.symm.le

end Compactness

/-! ### The cross-index for the group of order two -/

section Units

open TopComb.CrossIndex

variable {P : Type*} [PartialOrder P] [MulAction ℤˣ P]

/-- Level maps to `±1, …, ±(k + 1)` are the `ℤˣ`-maps to `Q_k ℤˣ`. -/
theorem hasLevelMap_iff_nonempty_gMap (k : ℕ) :
    HasLevelMap (fun p : P => (-1 : ℤˣ) • p) (k + 1) ↔ Nonempty (GMap ℤˣ P (Qn ℤˣ k)) := by
  constructor
  · rintro ⟨h, hh⟩
    let s : P → ℤˣ := fun p => if (h p).positive then 1 else -1
    have hs : ∀ (g : ℤˣ) p, s (g • p) = g * s p := by
      intro g p
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · simp only [s, hh p, SignedLevel.neg_positive]
        cases (h p).positive <;> simp
    have hv : ∀ (g : ℤˣ) p, (h (g • p)).level = (h p).level := by
      intro g p
      rcases Int.units_eq_one_or g with rfl | rfl
      · simp
      · rw [hh p]; rfl
    refine ⟨GMap.ofSignVal s (fun p => (h p).level) hs hv fun p q hpq => ?_⟩
    rcases SignedLevel.le_iff.mp (h.monotone hpq) with he | hlt
    · exact .inl ⟨by simp only [s, he], by rw [he]⟩
    · exact .inr hlt
  · rintro ⟨f⟩
    have hsg : ∀ p, (f p).sign = 1 ∨ (f p).sign = -1 := fun p => Int.units_eq_one_or _
    refine ⟨⟨fun p => ⟨(f p).val, decide ((f p).sign = 1)⟩, fun p q hpq => ?_⟩, fun p => ?_⟩
    · rcases f.monotone hpq with he | hlt
      · exact SignedLevel.le_iff.mpr (.inl (by simp only [he]))
      · exact SignedLevel.le_iff.mpr (.inr hlt)
    · change (⟨(f ((-1 : ℤˣ) • p)).val, decide ((f ((-1 : ℤˣ) • p)).sign = 1)⟩ :
        SignedLevel (k + 1)) = ⟨(f p).val, !decide ((f p).sign = 1)⟩
      rw [f.val_smul, f.sign_smul]
      rcases hsg p with h1 | h1 <;> rw [h1] <;> simp

variable [CovariantClass ℤˣ P (· • ·) (· ≤ ·)]

/-- **The cross-index for `G = ℤ/2`**: for a finite free `ℤˣ`-poset, `xind P + 1` is
`crossLevels ν = Xind(P) + 1` of `TopComb.CrossIndex` for the involution `ν p = (-1) • p`. -/
theorem succ_xind_units_eq_crossLevels [Finite P] (hP : IsFreeAction ℤˣ P) :
    WithBot.succ (xind ℤˣ P) = crossLevels (fun p : P => (-1 : ℤˣ) • p) := by
  let ν : P → P := fun p => (-1 : ℤˣ) • p
  have hν : StrictMono ν := fun p q h => gsmul_lt_gsmul (-1 : ℤˣ) h
  have hν2 : ∀ p, ν (ν p) = p := fun p => by simp [ν, smul_smul]
  have hν0 : ∀ p, ¬p ≤ ν p := fun p h => by
    have h' : ν p ≤ p := by simpa [hν2] using hν.monotone h
    have := hP (le_antisymm h' h)
    exact absurd this (by decide)
  -- `HasLevelMap ν m` is `xind P + 1 ≤ m`
  have hiff : ∀ m : ℕ, HasLevelMap ν m ↔ WithBot.succ (xind ℤˣ P) ≤ m := by
    rintro (_ | k)
    · constructor
      · rintro ⟨f, -⟩
        have : IsEmpty P := ⟨fun p => (f p).level.elim0⟩
        simp [xind_eq_bot]
      · intro h
        have hb : xind ℤˣ P = ⊥ := by
          by_contra hne
          obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
          rw [← ha, WithBot.succ_coe] at h
          exact absurd (le_zero_iff.mp h) (Order.succ_ne_bot a)
        have : IsEmpty P := xind_eq_bot_iff.mp hb
        exact ⟨⟨isEmptyElim, fun p => isEmptyElim p⟩, fun p => isEmptyElim p⟩
    · rw [hasLevelMap_iff_nonempty_gMap, ← xind_le_iff]
      exact Z2.withBotSucc_le_natCast_succ_iff.symm
  have hc := hasLevelMap_crossLevels hν hν2 hν0
  have hle := (hiff _).mp hc
  obtain ⟨j, hj⟩ : ∃ j : ℕ, WithBot.succ (xind ℤˣ P) = j := by
    have hne : WithBot.succ (xind ℤˣ P) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    exact ⟨_, (ENat.natCast_toNat hne).symm⟩
  rw [hj] at hle ⊢
  have := crossLevels_le ((hiff j).mpr hj.le)
  exact le_antisymm hle (by exact_mod_cast this)

/-- For a nonempty finite free `ℤˣ`-poset, `xind P = n` iff the cross-index of Simonyi, Tardif
and Zsbán is `n`. -/
theorem xind_units_eq_iff_crossIndex [Finite P] (hP : IsFreeAction ℤˣ P) (n : ℕ) :
    xind ℤˣ P = n ↔ crossIndex (fun p : P => (-1 : ℤˣ) • p) = n := by
  have h := succ_xind_units_eq_crossLevels hP
  unfold crossIndex
  constructor
  · intro hx
    rw [hx, Z2.withBotSucc_natCast] at h
    have : crossLevels (fun p : P => (-1 : ℤˣ) • p) = n + 1 := by exact_mod_cast h.symm
    rw [this]; push_cast; ring
  · intro hc
    have hc' : crossLevels (fun p : P => (-1 : ℤˣ) • p) = n + 1 := by omega
    rw [hc'] at h
    have h' : WithBot.succ (xind ℤˣ P) ≤ (n + 1 : ℕ) := by rw [h]
    refine le_antisymm (Z2.withBotSucc_le_natCast_succ_iff.mp h') ?_
    have h'' : ((n + 1 : ℕ) : ℕ∞) ≤ WithBot.succ (xind ℤˣ P) := by rw [h]
    exact Z2.natCast_succ_le_withBotSucc_iff.mp h''

end Units

end TopComb.CrossIndexG
