import Mathlib

open Matrix Finset
open scoped ComplexOrder MatrixOrder

abbrev ClarisseWocjanCriterion.Index (r d : ℕ) := Fin r → Fin d

def ClarisseWocjanCriterion.ketPos {r : ℕ} (k : Fin r) : Fin (2 * r) :=
  ⟨2 * k.val, by omega⟩

def ClarisseWocjanCriterion.braPos {r : ℕ} (k : Fin r) : Fin (2 * r) :=
  ⟨2 * k.val + 1, by omega⟩

def ClarisseWocjanCriterion.party {r : ℕ} (p : Fin (2 * r)) : Fin r :=
  ⟨p.val / 2, by omega⟩

def ClarisseWocjanCriterion.merge {r d : ℕ}
    (a b : ClarisseWocjanCriterion.Index r d) (p : Fin (2 * r)) : Fin d :=
  if p.val % 2 = 0 then a (ClarisseWocjanCriterion.party p)
  else b (ClarisseWocjanCriterion.party p)

def ClarisseWocjanCriterion.entry {r d : ℕ}
    (A : Matrix (ClarisseWocjanCriterion.Index r d) (ClarisseWocjanCriterion.Index r d) ℂ)
    (i : Fin (2 * r) → Fin d) : ℂ :=
  A (fun k => i (ClarisseWocjanCriterion.ketPos k))
    (fun k => i (ClarisseWocjanCriterion.braPos k))

def ClarisseWocjanCriterion.permute {r d : ℕ} (σ : Equiv.Perm (Fin (2 * r)))
    (A : Matrix (ClarisseWocjanCriterion.Index r d) (ClarisseWocjanCriterion.Index r d) ℂ) :
    Matrix (ClarisseWocjanCriterion.Index r d) (ClarisseWocjanCriterion.Index r d) ℂ :=
  fun a b => ClarisseWocjanCriterion.entry A
    (fun p => ClarisseWocjanCriterion.merge a b (σ p))

open Classical in
noncomputable def ClarisseWocjanCriterion.traceNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  RCLike.re (CFC.sqrt (Aᴴ * A)).trace

def ClarisseWocjanCriterion.IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

-- Preimage of the zero-based even positions.
def ClarisseWocjanCriterion.rowSet {r : ℕ} (σ : Equiv.Perm (Fin (2 * r))) :
    Finset (Fin (2 * r)) :=
  univ.filter (fun p => (σ p).val % 2 = 0)

-- Exchange the ket and bra positions of every factor at once.
def ClarisseWocjanCriterion.J (r : ℕ) : Equiv.Perm (Fin (2 * r)) :=
  Function.Involutive.toPerm (fun p =>
    if p.val % 2 = 0 then ClarisseWocjanCriterion.braPos (ClarisseWocjanCriterion.party p)
    else ClarisseWocjanCriterion.ketPos (ClarisseWocjanCriterion.party p)) (by
      intro p
      dsimp only
      split_ifs <;> apply Fin.ext <;>
        dsimp [ClarisseWocjanCriterion.braPos, ClarisseWocjanCriterion.ketPos,
          ClarisseWocjanCriterion.party] at * <;> omega)

def wishpool_target_prop : Prop :=
  ∀ (r d : ℕ), 1 ≤ r → 2 ≤ d → ∀ (σ μ : Equiv.Perm (Fin (2 * r))),
    (∀ ρ : Matrix (ClarisseWocjanCriterion.Index r d) (ClarisseWocjanCriterion.Index r d) ℂ,
      ClarisseWocjanCriterion.IsDensity ρ →
      ClarisseWocjanCriterion.traceNorm (ClarisseWocjanCriterion.permute σ ρ) =
        ClarisseWocjanCriterion.traceNorm (ClarisseWocjanCriterion.permute μ ρ)) ↔
    ClarisseWocjanCriterion.rowSet μ = ClarisseWocjanCriterion.rowSet σ ∨
      ClarisseWocjanCriterion.rowSet μ = (ClarisseWocjanCriterion.rowSet σ)ᶜ ∨
      ClarisseWocjanCriterion.rowSet μ =
        (ClarisseWocjanCriterion.rowSet σ).map (ClarisseWocjanCriterion.J r).toEmbedding ∨
      ClarisseWocjanCriterion.rowSet μ =
        ((ClarisseWocjanCriterion.rowSet σ).map (ClarisseWocjanCriterion.J r).toEmbedding)ᶜ
