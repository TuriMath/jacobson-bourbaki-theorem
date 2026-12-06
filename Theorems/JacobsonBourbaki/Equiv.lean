import Theorems.JacobsonBourbaki.A
import Theorems.JacobsonBourbaki.B

/-!
# Jacobson–Bourbaki: statements A and B are equivalent (Euler)

The two statements are matched component by component: subfields (`Subfield` vs. a set with closure
properties), finite codimension (`FiniteDimensional` vs. a finite spanning family), subrings of
`End E` (`Subring` vs. closure properties), and finite dimension over `λ(E)` (finite spanning
`Finset` vs. an indexed family). Neither statement is proved here, only translated into the other.
-/

universe u

namespace TuriMath.JacobsonBourbaki

open scoped BigOperators

section Bridges

theorem sum_apply {E : Type u} [Field E] {ι : Type*} (s : Finset ι) (f : ι → AddMonoid.End E)
    (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

variable {E : Type u} [Field E]

theorem subfield_iff (S : Set E) :
    B.IsSubfieldSet S ↔ ∃ F : Subfield E, (F : Set E) = S := by
  constructor
  · rintro ⟨h0, h1, hadd, hneg, hmul, hinv⟩
    exact ⟨{ carrier := S, zero_mem' := h0, one_mem' := h1,
             add_mem' := fun {a b} ha hb => hadd a ha b hb,
             neg_mem' := fun {a} ha => hneg a ha,
             mul_mem' := fun {a b} ha hb => hmul a ha b hb,
             inv_mem' := fun a ha => by
               by_cases h : a = 0
               · simpa [h] using h0
               · exact hinv a ha h }, rfl⟩
  · rintro ⟨F, rfl⟩
    exact ⟨F.zero_mem, F.one_mem, fun a ha b hb => F.add_mem ha hb, fun a ha => F.neg_mem ha,
      fun a ha b hb => F.mul_mem ha hb, fun a ha _ => F.inv_mem ha⟩

theorem finCodim_iff (F : Subfield E) :
    FiniteDimensional F E ↔ B.FinCodim (F : Set E) := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.fg_top
    refine ⟨s.card, fun i => (s.equivFin.symm i : E), fun x => ?_⟩
    have hx : x ∈ Submodule.span F (s : Set E) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hx
    obtain ⟨f, -, rfl⟩ := hx
    refine ⟨fun i => (f (s.equivFin.symm i) : F), fun i => (f _).2, ?_⟩
    rw [← Finset.sum_coe_sort s]
    refine Fintype.sum_equiv s.equivFin _ _ (fun b => ?_)
    simp [Subfield.smul_def]
  · rintro ⟨n, b, hb⟩
    refine ⟨⟨Finset.univ.image b, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, hc, rfl⟩ := hb x
    refine Submodule.sum_mem _ fun i _ => ?_
    have : c i * b i = (⟨c i, hc i⟩ : F) • b i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem subring_iff (S : Set (E →+ E)) :
    B.IsSubringEnd S ↔ ∃ R : Subring (AddMonoid.End E), (R : Set (AddMonoid.End E)) = S := by
  constructor
  · rintro ⟨h0, h1, hadd, hneg, hmul⟩
    exact ⟨{ carrier := S, zero_mem' := h0, one_mem' := h1,
             add_mem' := fun {a b} ha hb => hadd a ha b hb,
             neg_mem' := fun {a} ha => hneg a ha,
             mul_mem' := fun {a b} ha hb => hmul a ha b hb }, rfl⟩
  · rintro ⟨R, rfl⟩
    exact ⟨R.zero_mem, R.one_mem, fun a ha b hb => R.add_mem ha hb, fun a ha => R.neg_mem ha,
      fun a ha b hb => R.mul_mem ha hb⟩

theorem finDim_iff (S : Set (E →+ E)) : A.IsFinDimOver S ↔ B.FinDimOverE S := by
  classical
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s.card, fun i => (s.equivFin.symm i : E →+ E), fun i => hs (s.equivFin.symm i).2, ?_⟩
    intro r hr
    obtain ⟨c, rfl⟩ := h r hr
    refine ⟨fun i => c (s.equivFin.symm i), fun x => ?_⟩
    refine (sum_apply s _ x).trans ?_
    rw [← Finset.sum_coe_sort s]
    refine Fintype.sum_equiv s.equivFin _ _ (fun b => ?_)
    simp only [Equiv.symm_apply_apply]
    rfl
  · rintro ⟨n, g, hg, h⟩
    refine ⟨Finset.univ.image g, ?_, ?_⟩
    · intro b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
      exact hg i
    · intro r hr
      obtain ⟨c, hc⟩ := h r hr
      refine ⟨fun b => ∑ i ∈ Finset.univ.filter (fun i => g i = b), c i, ?_⟩
      ext x
      refine (hc x).trans (Eq.trans ?_ (sum_apply _ _ x).symm)
      have h1 : ∀ b ∈ (Finset.univ.image g : Finset (AddMonoid.End E)),
          ((A.lam (∑ i ∈ Finset.univ.filter (fun i => g i = b), c i) * b) x) =
            ∑ i ∈ Finset.univ.filter (fun i => g i = b), c i * g i x := by
        intro b _
        have : ((A.lam (∑ i ∈ Finset.univ.filter (fun i => g i = b), c i) * b) x) =
            (∑ i ∈ Finset.univ.filter (fun i => g i = b), c i) * b x := rfl
        rw [this, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
        rfl
      rw [Finset.sum_congr rfl h1]
      exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem g
        (Finset.mem_univ i)) _).symm

end Bridges

/-- Statements A and B of the Jacobson–Bourbaki correspondence are equivalent. -/
theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro h E _
    obtain ⟨h1, h2⟩ := h E
    refine ⟨fun S hS hfc => ?_, fun S hS hlam hfd => ?_⟩
    · obtain ⟨F, rfl⟩ := (subfield_iff S).1 hS
      obtain ⟨⟨R, hR⟩, hl, hd, hf⟩ := h1 F ((finCodim_iff F).2 hfc)
      exact ⟨(subring_iff (B.EndOver (F : Set E))).2 ⟨R, hR⟩, hl, (finDim_iff _).1 hd, hf⟩
    · obtain ⟨R, rfl⟩ := (subring_iff S).1 hS
      obtain ⟨F, hF, hfin, hE⟩ := h2 R hlam ((finDim_iff _).2 hfd)
      have hF' : A.fixedBy (R : Set (AddMonoid.End E)) = B.FixedBy (R : Set (AddMonoid.End E)) := rfl
      rw [hF'] at hF
      rw [← hF]
      exact ⟨(subfield_iff _).2 ⟨F, rfl⟩, (finCodim_iff F).1 hfin, hE⟩
  · intro h E _
    obtain ⟨h1, h2⟩ := h E
    refine ⟨fun F hF => ?_, fun R hlam hfd => ?_⟩
    · obtain ⟨hs, hl, hd, hf⟩ := h1 (F : Set E) ((subfield_iff _).2 ⟨F, rfl⟩)
        ((finCodim_iff F).1 hF)
      exact ⟨(subring_iff _).1 hs, hl, (finDim_iff _).2 hd, hf⟩
    · obtain ⟨hs, hfin, hE⟩ := h2 (R : Set (AddMonoid.End E)) ((subring_iff _).2 ⟨R, rfl⟩)
        hlam ((finDim_iff _).1 hfd)
      obtain ⟨F, hF⟩ := (subfield_iff _).1 hs
      refine ⟨F, hF, (finCodim_iff F).2 (hF ▸ hfin), ?_⟩
      exact (congrArg B.EndOver hF).trans hE

end TuriMath.JacobsonBourbaki
