from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent


def test_exact_zero_float_verification() -> None:
    res = subprocess.run(
        [sys.executable, str(REPO_ROOT / "scripts" / "verify_finite_free_otto_villani.py")],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    assert "ZERO_FLOAT_AST_CLEAN" in res.stdout
    assert "ALL 4 VERIFICATION LAYERS PASSED!" in res.stdout

    cert = json.loads((REPO_ROOT / "data" / "verification_certificate.json").read_text(encoding="utf-8"))
    assert cert["ast_audit"]["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert cert["ast_audit"]["violations"] == 0
    assert cert["vieta_sturm_liouville_duality"]["jacobi_symbolic_ab_weierstrass_exact_zero"] is True
    assert cert["phase_transitions_and_gaps"]["hermite_d4_fixed_var_witness"]["rational_exp_upper_bound_lt_disc_ratio"] is True
    assert cert["phase_transitions_and_gaps"]["circular_d3_gap_witness"]["rational_exp_upper_bound_lt_disc_ratio"] is True
    assert len(cert["master_sha256"]) == 64
