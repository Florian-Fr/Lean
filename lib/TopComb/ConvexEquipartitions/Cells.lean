module

public import TopComb.Arrangement.Salvetti.Configuration
public import TopComb.AKS.Ozaydin
public import TopComb.Connectivity.Configuration

@[expose] public section

/-!
# The poset of cells of the configuration space with the action of the symmetric group

The strata of the configuration space `F(ℝ^d, n)` for the lexicographic order of the points form the
poset `Cell d n`, a special case of `TopComb.ConfigurationCell`: `p ≤ q` if every `p.Before k a b`
implies that `a` comes before `b` in `q` at the index `k`, or that `a` and `b` are separated in `q`,
in either order, at a smaller index. This is the order by inclusion of the closures of the strata.
The minimal elements are the total orders by the last coordinate of points that agree in all other
coordinates, and the maximal elements are the total orders by the first coordinate. The face poset
of the cell complex in the paper has the opposite order: there the total orders by the last
coordinate are the facets.

* `ConfigurationCell.instMulAction`: the action of the permutations of the index set, by
  `(σ • p).R k a b ↔ p.R k (σ⁻¹ a) (σ⁻¹ b)`; it is free (`smul_eq_self_iff`), preserves the order
  (`smul_le_smul_iff`), and two comparable elements of one orbit are equal
  (`smul_eq_of_le`);
* `ofInjective_tupAct`: the cell of a permuted configuration;
* `cellComplex d n`: the nonempty chains of `Cell d n`, a free complex (`freeCx_cellComplex`).

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb

namespace ConfigurationCell

variable {κ W : Type*} [LinearOrder κ]

/-- The permutations of the index set act on the flags of ordered partitions. -/
instance instMulAction : MulAction (Equiv.Perm W) (ConfigurationCell κ W) where
  smul σ p :=
    { R := fun k a b => p.R k (σ⁻¹ a) (σ⁻¹ b)
      total := fun k a b => p.total k _ _
      trans := fun k a b c => p.trans k _ _ _
      refines := fun j k h a b => p.refines j k h _ _
      separates := fun a b h => σ⁻¹.injective (p.separates _ _ h) }
  one_smul _ := rfl
  mul_smul σ τ p := by
    change ConfigurationCell.mk _ _ _ _ _ = ConfigurationCell.mk _ _ _ _ _
    congr 1

theorem smul_R (σ : Equiv.Perm W) (p : ConfigurationCell κ W) (k : κ) (a b : W) :
    (σ • p).R k a b ↔ p.R k (σ⁻¹ a) (σ⁻¹ b) := Iff.rfl

theorem smul_before (σ : Equiv.Perm W) (p : ConfigurationCell κ W) (k : κ) (a b : W) :
    (σ • p).Before k a b ↔ p.Before k (σ⁻¹ a) (σ⁻¹ b) := Iff.rfl

variable [Finite κ]

theorem smul_le_smul {p q : ConfigurationCell κ W} (σ : Equiv.Perm W) (h : p ≤ q) :
    σ • p ≤ σ • q := fun k a b hk => h k (σ⁻¹ a) (σ⁻¹ b) hk

theorem smul_le_smul_iff {p q : ConfigurationCell κ W} (σ : Equiv.Perm W) :
    σ • p ≤ σ • q ↔ p ≤ q :=
  ⟨fun h => by simpa using smul_le_smul σ⁻¹ h, smul_le_smul σ⟩

variable [Finite W]

/-- Comparable elements of one orbit are equal. -/
theorem smul_eq_of_le {p : ConfigurationCell κ W} {σ : Equiv.Perm W} (h : σ • p ≤ p) :
    σ • p = p := by
  have hpow : ∀ m : ℕ, σ ^ m • p ≤ p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul]; exact (smul_le_smul _ h).trans ih
  refine le_antisymm h ?_
  have h1 := smul_le_smul σ (hpow (orderOf σ - 1))
  rwa [← mul_smul, ← pow_succ', Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one,
    one_smul] at h1

omit [Finite κ] in
/-- The action is free. -/
theorem smul_eq_self_iff {p : ConfigurationCell κ W} {σ : Equiv.Perm W} :
    σ • p = p ↔ σ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  have hR : ∀ k a b, p.R k (σ a) (σ b) ↔ p.R k a b := by
    intro k a b
    conv_lhs => rw [← h]
    simp [smul_R]
  have h1 : ∀ (k : κ) (a : W) (m : ℕ), p.R k a (σ a) → p.R k a ((σ ^ m) a) := by
    intro k a m ha
    induction m with
    | zero => simpa using (p.total k a a).elim id id
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact p.trans k _ _ _ ha ((hR k _ _).2 ih)
  have h2 : ∀ (k : κ) (a : W) (m : ℕ), p.R k (σ a) a → p.R k ((σ ^ m) a) a := by
    intro k a m ha
    induction m with
    | zero => simpa using (p.total k a a).elim id id
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact p.trans k _ _ _ ((hR k _ _).2 ih) ha
  have hinv : σ ^ (orderOf σ - 1) = σ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
  ext a
  refine (p.separates _ _ fun k => ?_ : a = σ a).symm
  have h3 : p.R k a (σ a) ↔ p.R k (σ⁻¹ a) a := by simpa using hR k (σ⁻¹ a) a
  have h4 : p.R k (σ a) a ↔ p.R k a (σ⁻¹ a) := by simpa using hR k a (σ⁻¹ a)
  rcases p.total k a (σ a) with ha | ha
  · refine ⟨ha, h4.2 ?_⟩
    simpa [hinv] using h1 k a (orderOf σ - 1) ha
  · refine ⟨h3.2 ?_, ha⟩
    simpa [hinv] using h2 k a (orderOf σ - 1) ha

end ConfigurationCell

namespace ConvexEquipartitions

/-- The poset of cells of the configuration space of `n` points in `ℝ^d`. -/
abbrev Cell (d n : ℕ) : Type := ConfigurationCell (Fin d) (Fin n)

variable {d n : ℕ}

instance : Finite (Cell d n) :=
  Finite.of_injective (fun p : Cell d n => p.R) fun p q h => by
    cases p
    cases q
    congr

noncomputable instance : Fintype (Cell d n) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Cell d n) := Classical.decEq _

/-- The cell of a permuted configuration. -/
theorem ofInjective_tupAct (σ : Equiv.Perm (Fin n)) {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x) :
    ConfigurationCell.ofInjective (tupAct σ x) (hx.comp σ.symm.injective) =
      σ • ConfigurationCell.ofInjective x hx := rfl

/-- The nonempty chains of the poset of cells. -/
def cellComplex (d n : ℕ) : Set (Finset (Cell d n)) :=
  {c | c.Nonempty ∧ IsChain (· ≤ ·) (c : Set (Cell d n))}

/-- No chain contains two different elements of one orbit. -/
theorem smul_eq_of_mem_cellComplex {c : Finset (Cell d n)} (hc : c ∈ cellComplex d n)
    {u : Cell d n} (hu : u ∈ c) {σ : Equiv.Perm (Fin n)} (hσ : σ • u ∈ c) : σ • u = u := by
  rcases hc.2.total (mem_coe.2 hσ) (mem_coe.2 hu) with h | h
  · exact ConfigurationCell.smul_eq_of_le h
  · have h1 : σ⁻¹ • u ≤ u := by
      simpa using ConfigurationCell.smul_le_smul σ⁻¹ h
    have h2 := ConfigurationCell.smul_eq_of_le h1
    rw [inv_smul_eq_iff] at h2
    exact h2.symm

/-- **The chains of cells form a free complex.** -/
theorem freeCx_cellComplex : AKS.FreeCx (Equiv.Perm (Fin n)) (cellComplex d n) where
  nonempty _ hc := hc.1
  down _ hc _ h h' := ⟨h', hc.2.mono (coe_subset.2 h)⟩
  inv σ c hc := by
    refine ⟨by simpa [AKS.fAct] using hc.1, ?_⟩
    intro a ha b hb hab
    rw [mem_coe, AKS.mem_fAct] at ha hb
    have h := hc.2.total (mem_coe.2 ha) (mem_coe.2 hb)
    rwa [ConfigurationCell.smul_le_smul_iff, ConfigurationCell.smul_le_smul_iff] at h
  free σ c hc h := by
    obtain ⟨u, hu⟩ := hc.1
    have h1 : σ⁻¹ • u ∈ c := by rwa [← AKS.mem_fAct, h]
    have h2 := ConfigurationCell.smul_eq_self_iff.1 (smul_eq_of_mem_cellComplex hc hu h1)
    exact inv_eq_one.1 h2

end ConvexEquipartitions

end TopComb
