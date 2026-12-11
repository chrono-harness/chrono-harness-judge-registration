"""Run the installed CodeQL landing selector from the original workflow entry."""
import os

os.execvp("chrono-host-release", ["chrono-host-release", "select-dependency-landing", "--codeql-only"])
