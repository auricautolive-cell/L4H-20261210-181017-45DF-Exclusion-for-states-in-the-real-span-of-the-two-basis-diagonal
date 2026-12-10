import Mathlib

open Complex Matrix
open scoped ComplexOrder

/-- Matrices are written in the standard coordinates of `ℂ^d`; an orthonormal basis is
given by the columns of a unitary matrix.  Left KD symbol for bases `A = (a_x)`,
`B = (b_k)` (columns of `a`, `b`):
`S_C(x,k) = ⟨a_x, C b_k⟩ / ⟨a_x, b_k⟩` (source §1). -/
noncomputable def genSymbol {d : ℕ} (a b C : Matrix (Fin d) (Fin d) ℂ) (x k : Fin d) : ℂ :=
  (aᴴ * C * b) x k / (aᴴ * b) x k

/-- KD-real: every symbol value is real (source §1). -/
def GenKDReal {d : ℕ} (a b C : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ x k, (genSymbol a b C x k).im = 0

/-- SLD equation `(Lρ + ρL)/2 = i[ρ,X]` (source eq. (sld)). -/
def GenIsSLD {d : ℕ} (ρ X L : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (1 / 2 : ℂ) • (L * ρ + ρ * L) = I • (ρ * X - X * ρ)

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (a b : Matrix (Fin d) (Fin d) ℂ),
    a ∈ Matrix.unitaryGroup (Fin d) ℂ → b ∈ Matrix.unitaryGroup (Fin d) ℂ →
    (∀ x k, (aᴴ * b) x k ≠ 0) →
    ∀ (f g : Fin d → ℝ) (X L : Matrix (Fin d) (Fin d) ℂ),
      -- ρ lies in the real span of Hermitian matrices diagonal in `A` or in `B`
      let ρ : Matrix (Fin d) (Fin d) ℂ :=
        a * Matrix.diagonal (fun x => (f x : ℂ)) * aᴴ +
          b * Matrix.diagonal (fun k => (g k : ℂ)) * bᴴ
      ρ.PosSemidef → ρ.trace = 1 →
      X.IsHermitian → GenKDReal a b X →
      L.IsHermitian → GenKDReal a b L → GenIsSLD ρ X L →
      (ρ * L * L).trace = 0 ∧ ρ * X = X * ρ
