"""Lightweight standalone CLI/hook tools (zero heavy mirror imports)."""

from .destructive_tripwire import (
    DEFAULT_LOG_PATH,
    FILE_MUTATION_TOOLS,
    LOG_ENV_VAR,
    check_command,
    check_hook_payload,
    check_path,
    format_reason,
)

__all__ = [
    "DEFAULT_LOG_PATH",
    "FILE_MUTATION_TOOLS",
    "LOG_ENV_VAR",
    "check_command",
    "check_hook_payload",
    "check_path",
    "format_reason",
]
