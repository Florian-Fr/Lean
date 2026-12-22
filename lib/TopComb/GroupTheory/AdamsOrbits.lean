module

public import TopComb.GroupTheory.AdamsKernel

/-!
# Coprime Adams operations on representations and irreducible orbits

A coprime operation preserves actual representations. Two irreducibles have the
same fixed-point dimensions if and only if they are in the same Adams orbit.
Taking one irreducible per orbit gives an integral basis of the dimension image.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory CategoryTheory.Limits
open scoped Classical ZeroObject

namespace TopComb.BorelSmith

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

open Adams

/-- Coprime power substitution sends a simple representation to a simple representation. -/
theorem adams_simple {n : ℕ} (hn : n.Coprime (Nat.card G)) (V : FDRep k G) [Simple V] :
    ∃ W : FDRep k G, Simple W ∧ adams n (SplitK0.of V : repRing k G) = SplitK0.of W := by
  obtain ⟨j, hj⟩ := adamsUnit_simple (ZMod.unitOfCoprime n hn)
    (⟨_, V, inferInstance, rfl⟩ : SimpleClass k G)
  obtain ⟨W, hW, hw⟩ := exists_simple j
  rw [adamsUnit_of_coprime] at hj
  exact ⟨W, hW, hj.trans hw⟩

/-- Coprime power substitution preserves the cone of actual representations. -/
theorem adams_of {n : ℕ} (hn : n.Coprime (Nat.card G)) (V : FDRep k G) :
    ∃ W : FDRep k G, adams n (SplitK0.of V : repRing k G) = SplitK0.of W := by
  refine simple_induction (fun x : repRing k G => ∃ W : FDRep k G, adams n x = SplitK0.of W)
    ?_ ?_ ?_ V
  · exact ⟨0, by rw [map_zero, SplitK0.of_zero]⟩
  · intro i
    obtain ⟨U, hU, hu⟩ := exists_simple i
    obtain ⟨W, _, hw⟩ := adams_simple hn U
    exact ⟨W, by rw [hu, hw]⟩
  · rintro x y ⟨U, hu⟩ ⟨W, hw⟩
    exact ⟨U ⊞ W, by rw [map_add, hu, hw, SplitK0.of_biprod]⟩

/-- The dimension function separates the Adams orbits of irreducibles. -/
theorem dim_simple_eq_iff (V W : FDRep k G) [Simple V] [Simple W] :
    dim k G (SplitK0.of V) = dim k G (SplitK0.of W) ↔
      ∃ n : ℕ, (Nat.card G).Coprime n ∧ ∀ g, W.character g = V.character (g ^ n) := by
  let i : SimpleClass k G := ⟨_, V, inferInstance, rfl⟩
  let j : SimpleClass k G := ⟨_, W, inferInstance, rfl⟩
  have he (n : ℕ) :
      cls j = adams n (cls i) ↔ ∀ g, W.character g = V.character (g ^ n) := by
    change (SplitK0.of W : repRing k G) = adams n (SplitK0.of V) ↔ _
    rw [eq_adams_iff, repRingCharacter_of, repRingCharacter_of]
  change dim k G (cls i) = dim k G (cls j) ↔ _
  constructor
  · rw [← normalForm_eq_iff, normalForm_cls, normalForm_cls]
    intro h
    obtain ⟨a, ha⟩ := representative_spec (cls i)
    obtain ⟨b, hb⟩ := representative_spec (cls j)
    refine ⟨(b⁻¹ * a).val.val, (ZMod.val_coe_unit_coprime _).symm, (he _).mp ?_⟩
    change cls j = adamsUnit (b⁻¹ * a) (cls i)
    rw [adamsUnit_mul, ha, h, ← hb, ← adamsUnit_mul, inv_mul_cancel, adamsUnit_one]
  · rintro ⟨n, hn, h⟩
    rw [(he n).mpr h, dim_adams hn.symm]

namespace Adams

/-- The chosen irreducible representatives of the Adams orbits. -/
def OrbitRep (k : Type*) [Field k] [CharZero k] (G : Type*) [Group G] [Fintype G] :=
  {i : SimpleClass k G // representative (cls i) = cls i}

lemma exists_orbitRep (i : SimpleClass k G) :
    ∃ j : OrbitRep k G, representative (cls i) = cls j.val := by
  obtain ⟨a, ha⟩ := representative_spec (cls i)
  obtain ⟨j, hj⟩ := adamsUnit_simple a i
  exact ⟨⟨j, by rw [← hj, representative_adamsUnit, ha]⟩, ha.symm.trans hj⟩

/-- The dimension function contributed by one orbit. -/
def orbitDim (i : OrbitRep k G) : dimensions k G := (dim k G).rangeRestrict (cls i.val)

theorem linearIndependent_orbitDim :
    LinearIndependent ℤ (orbitDim (k := k) (G := G)) := by
  have hli : LinearIndependent ℤ (fun i : OrbitRep k G => cls i.val) :=
    linearIndependent_cls.comp (fun i : OrbitRep k G => i.val) (fun _ _ h => Subtype.ext h)
  rw [linearIndependent_iff'] at hli ⊢
  intro s f h
  apply hli s f
  have hd : dim k G (∑ i ∈ s, f i • cls i.val) = 0 := by
    change ((dim k G).rangeRestrict (∑ i ∈ s, f i • cls i.val)).val = 0
    rw [map_sum]
    simp only [map_zsmul]
    exact congrArg Subtype.val h
  have he := normalForm_eq_zero_of_dim_eq_zero hd
  rw [map_sum] at he
  simpa only [map_zsmul, normalForm_cls, show ∀ i : OrbitRep k G,
      representative (cls i.val) = cls i.val from fun i => i.property] using he

theorem span_orbitDim :
    ⊤ ≤ Submodule.span ℤ (Set.range (orbitDim (k := k) (G := G))) := by
  intro f _
  obtain ⟨x, hx⟩ := f.property
  have he : (dim k G).rangeRestrict (normalForm x) = f := Subtype.ext ((dim_normalForm x).trans hx)
  rw [← he, ← expansion x, map_sum, map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨j, hj⟩ := exists_orbitRep i
  rw [map_zsmul, map_zsmul, normalForm_cls, hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- An integral basis of the fixed dimension image indexed by the Adams orbits. -/
def orbitBasis : Module.Basis (OrbitRep k G) ℤ (dimensions k G) :=
  Module.Basis.mk linearIndependent_orbitDim span_orbitDim

lemma orbitBasis_apply (i : OrbitRep k G) : orbitBasis i = orbitDim i :=
  Module.Basis.mk_apply _ _ _

/-- The number of Adams orbits equals the number of conjugacy classes of cyclic subgroups. -/
theorem card_orbitRep (k : Type*) [Field k] [CharZero k] :
    Nat.card (OrbitRep k G) = Nat.card (cyclicClasses G) := by
  rw [← Module.finrank_eq_nat_card_basis (orbitBasis (k := k) (G := G)), rank_dimensions]

end Adams

end TopComb.BorelSmith
